#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
SmartOrganizer — MVP

• Ordena una carpeta (y subcarpetas) por TIPO o por CONTENIDO (pseudo-IA heurística opcional)
• Sugiere elementos a eliminar (vacíos, duplicados, basura habitual)
• Muestra PREVISUALIZACIÓN antes de aplicar
• Aplica MOVES (y envía a papelera si está disponible)

Dependencias opcionales (degradan con gracia si faltan):
- PySide6 (GUI)
- send2trash (para borrar a papelera)
- python-magic (detección MIME mejorada)
- pillow (para leer metadatos básicos de imágenes si se quiere extender)

Uso:
python SmartOrganizer.py

Autor: Pequeños (ChatGPT)
"""

from __future__ import annotations
import os
import sys
import re
import shutil
import hashlib
import mimetypes
import time
from dataclasses import dataclass, field
from datetime import datetime, timedelta
from typing import List, Optional, Tuple

# --- Dependencias opcionales
try:
    from send2trash import send2trash  # type: ignore
except Exception:
    send2trash = None  # fallback a mover a "_Trash"

try:
    import magic  # type: ignore  # python-magic
except Exception:
    magic = None

# --- PySide6 GUI
from PySide6.QtCore import Qt, QThread, Signal, QSize
from PySide6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout, QPushButton,
    QLabel, QLineEdit, QFileDialog, QRadioButton, QCheckBox, QTableWidget,
    QTableWidgetItem, QAbstractItemView, QHeaderView, QProgressBar, QMessageBox,
    QGroupBox, QGridLayout, QSplitter
)
from PySide6.QtGui import QIcon

# ----------------- Modelo de datos -----------------

@dataclass
class PlanItem:
    src: str
    action: str  # MOVE | DELETE | SKIP
    dst: Optional[str] = None
    reason: str = ""
    selected: bool = True
    size: int = 0
    mtime: float = 0.0
    duplicate_of: Optional[str] = None  # si es duplicado

# ----------------- Utilidades -----------------

def human_size(n: int) -> str:
    units = ["B", "KB", "MB", "GB", "TB"]
    s = float(n)
    for u in units:
        if s < 1024 or u == units[-1]:
            return f"{s:.1f} {u}"
        s /= 1024

def safe_join(base: str, *parts: str) -> str:
    # Ensures target stays inside base
    target = os.path.abspath(os.path.join(base, *parts))
    if not target.startswith(os.path.abspath(base)):
        raise ValueError("Ruta destino fuera del directorio base")
    return target

# Hash con lectura por bloques
_DEF_BLOCK = 1024 * 1024

def file_hash(path: str, algo: str = "sha1", max_bytes: Optional[int] = None) -> str:
    h = hashlib.new(algo)
    total = 0
    with open(path, 'rb') as f:
        while True:
            chunk = f.read(_DEF_BLOCK)
            if not chunk:
                break
            if max_bytes is not None and total >= max_bytes:
                break
            h.update(chunk)
            total += len(chunk)
    return h.hexdigest()

# ----------------- Clasificación -----------------

class Classifier:
    """Clasificador de destino por tipo o contenido."""
    def __init__(self, mode: str = "type"):
        self.mode = mode  # "type" | "content"

    def guess_mime(self, path: str) -> str:
        if magic is not None:
            try:
                m = magic.Magic(mime=True)
                return m.from_file(path) or "application/octet-stream"
            except Exception:
                pass
        mt, _ = mimetypes.guess_type(path)
        return mt or "application/octet-stream"

    def category_by_type(self, path: str) -> Tuple[str, str]:
        ext = (os.path.splitext(path)[1] or "").lower()
        mapping = {
            'images': {'.jpg','.jpeg','.png','.gif','.webp','.bmp','.tiff','.heic','.avif'},
            'videos': {'.mp4','.mkv','.avi','.mov','.wmv','.m4v','.3gp'},
            'audio': {'.mp3','.wav','.flac','.aac','.m4a','.ogg'},
            'docs': {'.pdf','.doc','.docx','.xls','.xlsx','.ppt','.pptx','.txt','.md','.rtf'},
            'archives': {'.zip','.rar','.7z','.tar','.gz','.bz2','.xz'},
            'code': {'.py','.js','.ts','.cs','.vb','.java','.go','.rb','.php','.html','.css','.json','.xml','.yml','.yaml'},
            'data': {'.csv','.parquet','.db','.sqlite','.sql'},
        }
        for cat, exts in mapping.items():
            if ext in exts:
                return cat, f"Por extensión {ext}"
        return 'others', f"Extensión no mapeada: {ext or '(sin extensión)'}"

    def category_by_content(self, path: str) -> Tuple[str, str]:
        mime = self.guess_mime(path)
        if mime.startswith('image/'):
            return 'images', f"MIME {mime} (contenido)"
        if mime.startswith('video/'):
            return 'videos', f"MIME {mime} (contenido)"
        if mime.startswith('audio/'):
            return 'audio', f"MIME {mime} (contenido)"
        if mime in ("application/pdf",):
            return 'docs', f"MIME {mime} (contenido)"
        if mime in ("application/zip","application/x-7z-compressed","application/x-rar-compressed","application/x-tar"):
            return 'archives', f"MIME {mime} (contenido)"
        if mime in ("application/json","application/xml","text/xml","text/csv"):
            return 'data', f"MIME {mime} (contenido)"
        if mime.startswith("text/"):
            # Heurística sencilla para código vs. texto
            try:
                with open(path, 'r', encoding='utf-8', errors='ignore') as f:
                    head = f.read(2000)
                if re.search(r"\b(class|def|import|public|private|function|var|let|namespace)\b", head):
                    return 'code', "Texto con sintaxis de código"
                return 'docs', "Texto plano"
            except Exception:
                pass
        return 'others', f"MIME {mime} (desconocido)"

    def choose_category(self, path: str) -> Tuple[str, str]:
        return self.category_by_type(path) if self.mode == "type" else self.category_by_content(path)

# ----------------- Motor de planificación -----------------

TRASH_NAMES = {".ds_store","thumbs.db","desktop.ini"}
TRASH_PATTERNS = [r"^~", r"\.tmp$", r"\.bak$", r"\.log$"]
TRASH_DIRS = {"__pycache__","node_modules",".git",".svn"}

class Planner:
    def __init__(self, base_dir: str, mode: str = "type", suggest_deletions: bool = True, detect_duplicates: bool = True):
        self.base_dir = os.path.abspath(base_dir)
        self.classifier = Classifier(mode)
        self.suggest_deletions = suggest_deletions
        self.detect_duplicates = detect_duplicates
        self.now = time.time()
    # self.hash_map ya no se usa, la lógica de duplicados está en plan()

    def is_in_base(self, p: str) -> bool:
        return os.path.abspath(p).startswith(self.base_dir)

    def target_for_category(self, cat: str) -> str:
        # Carpeta destino por categoría
        names = {
            'images': "Images",
            'videos': "Videos",
            'audio': "Audio",
            'docs': "Documents",
            'archives': "Archives",
            'code': "Code",
            'data': "Data",
            'others': "Others",
        }
        return safe_join(self.base_dir, names.get(cat, 'Others'))

    def is_trash_file(self, name: str) -> bool:
        n = name.lower()
        if n in TRASH_NAMES:
            return True
        for pat in TRASH_PATTERNS:
            if re.search(pat, n):
                return True
        return False

    def is_trash_dir(self, name: str) -> bool:
        return name.lower() in TRASH_DIRS

    def plan(self) -> List[PlanItem]:
        items: List[PlanItem] = []
        file_info = []
        for root, dirs, files in os.walk(self.base_dir):
            # Saltar directorios de destino y de control
            dirs[:] = [d for d in dirs if not self.is_trash_dir(d) and not re.match(r"^(Images|Videos|Audio|Documents|Archives|Code|Data|Others|_Trash)$", d, re.I)]
            for fn in files:
                full = os.path.join(root, fn)
                if not os.path.isfile(full):
                    continue
                try:
                    st = os.stat(full)
                except Exception:
                    continue
                size = st.st_size
                mtime = st.st_mtime
                file_info.append({
                    'path': full,
                    'name': fn,
                    'size': size,
                    'mtime': mtime
                })

        # Detección de duplicados por hash y tamaño
        hash_map = {}
        for info in file_info:
            if info['size'] == 0:
                continue
            try:
                h = file_hash(info['path'], 'sha1', max_bytes=8*1024*1024)
                key = (h, info['size'])
                if key not in hash_map:
                    hash_map[key] = []
                hash_map[key].append(info)
            except Exception:
                pass

        # Marcar duplicados
        path_to_dup = {}
        for files in hash_map.values():
            if len(files) > 1:
                # Ordenar por fecha de modificación (más antiguo primero)
                files_sorted = sorted(files, key=lambda x: x['mtime'])
                original = files_sorted[0]
                for dup in files_sorted[1:]:
                    path_to_dup[dup['path']] = original['path']

        items: List[PlanItem] = []
        for info in file_info:
            full = info['path']
            fn = info['name']
            size = info['size']
            mtime = info['mtime']

            # Reglas de sugerencia de borrado
            reason_del = None
            if self.suggest_deletions:
                if size == 0:
                    reason_del = "Archivo vacío"
                elif self.is_trash_file(fn):
                    reason_del = "Basura común"
                elif fn.lower().endswith('.log') and (self.now - mtime) > (30*24*3600):
                    reason_del = "Log antiguo (>30 días)"

            dup_of = path_to_dup.get(full)
            if self.detect_duplicates and dup_of:
                reason_del = reason_del or f"Duplicado de {os.path.relpath(dup_of, self.base_dir)}"

            if reason_del:
                items.append(PlanItem(src=full, action="DELETE", dst=None, reason=reason_del, size=size, mtime=mtime, duplicate_of=dup_of))
                continue

            # Clasificación para mover
            cat, why = self.classifier.choose_category(full)
            dst_dir = self.target_for_category(cat)
            dst = safe_join(dst_dir, os.path.basename(full))

            if os.path.abspath(full) == os.path.abspath(dst):
                action = "SKIP"
                reason = "Ya está en destino"
            else:
                action = "MOVE"
                reason = why

            items.append(PlanItem(src=full, action=action, dst=dst, reason=reason, size=size, mtime=mtime))

        return items

# ----------------- Worker de análisis/aplicación -----------------

class AnalyzeWorker(QThread):
    progress = Signal(int)
    finished = Signal(list)

    def __init__(self, planner: Planner):
        super().__init__()
        self.planner = planner

    def run(self):
        items = self.planner.plan()
        self.finished.emit(items)

class ApplyWorker(QThread):
    progress = Signal(int)
    log = Signal(str)
    finished = Signal(bool, str)

    def __init__(self, items: List[PlanItem], use_trash: bool, base_dir: str):
        super().__init__()
        self.items = [it for it in items if it.selected]
        self.use_trash = use_trash
        self.base_dir = base_dir

    def run(self):
        total = len(self.items)
        done = 0
        errors = 0
        for it in self.items:
            try:
                if it.action == "MOVE" and it.dst:
                    os.makedirs(os.path.dirname(it.dst), exist_ok=True)
                    # Si ya existe destino, añade sufijo
                    dst = it.dst
                    if os.path.exists(dst):
                        base, ext = os.path.splitext(dst)
                        k = 1
                        while True:
                            cand = f"{base} ({k}){ext}"
                            if not os.path.exists(cand):
                                dst = cand
                                break
                            k += 1
                    shutil.move(it.src, dst)
                    self.log.emit(f"MOV: {os.path.relpath(it.src, self.base_dir)} -> {os.path.relpath(dst, self.base_dir)}")
                elif it.action == "DELETE":
                    if self.use_trash and send2trash is not None:
                        send2trash(it.src)
                        self.log.emit(f"DEL→Trash: {os.path.relpath(it.src, self.base_dir)}")
                    else:
                        trash_dir = safe_join(self.base_dir, "_Trash")
                        os.makedirs(trash_dir, exist_ok=True)
                        dst = safe_join(trash_dir, os.path.basename(it.src))
                        if os.path.exists(dst):
                            base, ext = os.path.splitext(dst)
                            k = 1
                            while os.path.exists(dst := f"{base} ({k}){ext}"):
                                k += 1
                        shutil.move(it.src, dst)
                        self.log.emit(f"DEL→_Trash: {os.path.relpath(it.src, self.base_dir)}")
                else:
                    self.log.emit(f"SKIP: {os.path.relpath(it.src, self.base_dir)}")
            except Exception as ex:
                errors += 1
                self.log.emit(f"ERROR: {it.src} -> {it.dst or ''} :: {ex}")
            finally:
                done += 1
                self.progress.emit(int(100 * done / max(1, total)))
        ok = errors == 0
        msg = "Acciones aplicadas" if ok else f"Completado con {errors} errores"
        self.finished.emit(ok, msg)

# ----------------- GUI -----------------

class MainWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("SmartOrganizer — Ordena y limpia con previsualización")
        self.setMinimumSize(QSize(1100, 700))
        try:
            self.setWindowIcon(QIcon.fromTheme("folder"))
        except Exception:
            pass

        self.items: List[PlanItem] = []

        # Controles superiores
        top = QWidget()
        top_layout = QGridLayout(top)

        self.path_edit = QLineEdit()
        self.btn_browse = QPushButton("Seleccionar carpeta…")
        self.btn_browse.clicked.connect(self.choose_folder)

        self.rb_type = QRadioButton("Ordenar por TIPO")
        self.rb_type.setChecked(True)
        self.rb_content = QRadioButton("Ordenar por CONTENIDO (heurístico)")

        self.cb_suggest = QCheckBox("Sugerir eliminaciones (vacíos, duplicados, basura)")
        self.cb_suggest.setChecked(True)
        self.cb_dups = QCheckBox("Detectar duplicados (hash parcial)")
        self.cb_dups.setChecked(True)
        self.cb_trash = QCheckBox("Enviar a Papelera (si es posible)")
        self.cb_trash.setChecked(True)

        self.btn_analyze = QPushButton("Analizar y previsualizar")
        self.btn_apply = QPushButton("Aplicar cambios seleccionados")
        self.btn_export = QPushButton("Exportar plan a .txt")

        self.btn_analyze.clicked.connect(self.on_analyze)
        self.btn_apply.clicked.connect(self.on_apply)
        self.btn_export.clicked.connect(self.on_export)

        row = 0
        top_layout.addWidget(QLabel("Carpeta base:"), row, 0)
        top_layout.addWidget(self.path_edit, row, 1)
        top_layout.addWidget(self.btn_browse, row, 2)
        row += 1
        mode_box = QHBoxLayout()
        mode_box.addWidget(self.rb_type)
        mode_box.addWidget(self.rb_content)
        mwrap = QWidget(); mwrap.setLayout(mode_box)
        top_layout.addWidget(QLabel("Modo:"), row, 0)
        top_layout.addWidget(mwrap, row, 1, 1, 2)
        row += 1
        top_layout.addWidget(self.cb_suggest, row, 0, 1, 3)
        row += 1
        top_layout.addWidget(self.cb_dups, row, 0, 1, 3)
        row += 1
        top_layout.addWidget(self.cb_trash, row, 0, 1, 3)
        row += 1
        ctrls = QHBoxLayout()
        ctrls.addWidget(self.btn_analyze)
        ctrls.addWidget(self.btn_apply)
        ctrls.addWidget(self.btn_export)
        cwrap = QWidget(); cwrap.setLayout(ctrls)
        top_layout.addWidget(cwrap, row, 0, 1, 3)

        # Tabla de previsualización
        self.table = QTableWidget(0, 6)
        self.table.setHorizontalHeaderLabels(["✓", "Archivo", "Acción", "Destino", "Motivo", "Tamaño"])
        self.table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeToContents)
        self.table.horizontalHeader().setSectionResizeMode(1, QHeaderView.Stretch)
        self.table.horizontalHeader().setSectionResizeMode(2, QHeaderView.ResizeToContents)
        self.table.horizontalHeader().setSectionResizeMode(3, QHeaderView.Stretch)
        self.table.horizontalHeader().setSectionResizeMode(4, QHeaderView.Stretch)
        self.table.horizontalHeader().setSectionResizeMode(5, QHeaderView.ResizeToContents)
        self.table.setSelectionBehavior(QAbstractItemView.SelectRows)
        self.table.setEditTriggers(QAbstractItemView.NoEditTriggers)
        self.table.setAlternatingRowColors(True)

        # Barra de progreso y estado
        bottom = QHBoxLayout()
        self.progress = QProgressBar()
        self.lbl_summary = QLabel("Listo.")
        bottom.addWidget(self.progress)
        bottom.addWidget(self.lbl_summary)
        bottom_wrap = QWidget(); bottom_wrap.setLayout(bottom)

        # Consola/log
        self.log = QLabel()
        self.log.setTextInteractionFlags(Qt.TextSelectableByMouse)
        self.log.setStyleSheet("QLabel { font-family: Consolas, monospace; }")
        self.log.setMinimumHeight(24)

        center = QWidget()
        center_layout = QVBoxLayout(center)
        center_layout.addWidget(top)
        center_layout.addWidget(self.table)
        center_layout.addWidget(bottom_wrap)
        center_layout.addWidget(self.log)

        self.setCentralWidget(center)

        self.analyze_thread: Optional[AnalyzeWorker] = None
        self.apply_thread: Optional[ApplyWorker] = None

    # ------------- Helpers GUI -------------
    def choose_folder(self):
        path = QFileDialog.getExistingDirectory(self, "Selecciona carpeta a organizar")
        if path:
            self.path_edit.setText(path)

    def on_analyze(self):
        base = self.path_edit.text().strip()
        if not base or not os.path.isdir(base):
            QMessageBox.warning(self, "Carpeta inválida", "Selecciona una carpeta válida.")
            return
        mode = "type" if self.rb_type.isChecked() else "content"
        planner = Planner(base, mode, self.cb_suggest.isChecked(), self.cb_dups.isChecked())
        self.progress.setRange(0, 0)  # indeterminado
        self.lbl_summary.setText("Analizando…")
        self.log.setText("")
        self.analyze_thread = AnalyzeWorker(planner)
        self.analyze_thread.finished.connect(self.on_analysis_done)
        self.analyze_thread.start()

    def on_analysis_done(self, items: List[PlanItem]):
        self.items = items
        self.populate_table(items)
        total = len(items)
        moves = sum(1 for i in items if i.action == "MOVE")
        dels = sum(1 for i in items if i.action == "DELETE")
        skips = sum(1 for i in items if i.action == "SKIP")
        size_move = sum(i.size for i in items if i.action == "MOVE")
        size_del = sum(i.size for i in items if i.action == "DELETE")
        self.lbl_summary.setText(f"{total} elementos — mover: {moves} ({human_size(size_move)}), borrar: {dels} ({human_size(size_del)}), saltar: {skips}")
        self.progress.setRange(0, 1)
        self.progress.setValue(0)

    def populate_table(self, items: List[PlanItem]):
        self.table.setRowCount(0)
        for it in items:
            r = self.table.rowCount()
            self.table.insertRow(r)
            # Col 0: checkbox
            chk = QTableWidgetItem()
            chk.setFlags(Qt.ItemIsUserCheckable | Qt.ItemIsEnabled)
            chk.setCheckState(Qt.Checked if it.selected else Qt.Unchecked)
            self.table.setItem(r, 0, chk)
            # Col 1: archivo
            self.table.setItem(r, 1, QTableWidgetItem(os.path.relpath(it.src, self.path_edit.text().strip())))
            # Col 2: acción
            self.table.setItem(r, 2, QTableWidgetItem(it.action))
            # Col 3: destino
            self.table.setItem(r, 3, QTableWidgetItem(os.path.relpath(it.dst, self.path_edit.text().strip()) if it.dst else ""))
            # Col 4: motivo
            self.table.setItem(r, 4, QTableWidgetItem(it.reason))
            # Col 5: tamaño
            self.table.setItem(r, 5, QTableWidgetItem(human_size(it.size)))
        self.table.resizeRowsToContents()

    def collect_selection(self):
        for r, it in enumerate(self.items):
            state = self.table.item(r, 0).checkState()
            it.selected = (state == Qt.Checked)

    def on_apply(self):
        if not self.items:
            QMessageBox.information(self, "Nada que aplicar", "Primero analiza para generar el plan.")
            return
        base = self.path_edit.text().strip()
        self.collect_selection()
        to_do = [i for i in self.items if i.selected and i.action in ("MOVE","DELETE")]
        if not to_do:
            QMessageBox.information(self, "Nada seleccionado", "Marca al menos una acción para aplicar.")
            return
        ok = QMessageBox.question(self, "Confirmar", f"Se aplicarán {len(to_do)} acciones. ¿Continuar?")
        if ok != QMessageBox.StandardButton.Yes:
            return
        self.progress.setRange(0, 100)
        self.progress.setValue(0)
        self.log.setText("")
        self.apply_thread = ApplyWorker(to_do, self.cb_trash.isChecked(), base)
        self.apply_thread.progress.connect(self.progress.setValue)
        self.apply_thread.log.connect(self.append_log)
        self.apply_thread.finished.connect(self.on_apply_done)
        self.apply_thread.start()

    def append_log(self, msg: str):
        self.log.setText(self.log.text() + ("\n" if self.log.text() else "") + msg)

    def on_apply_done(self, ok: bool, message: str):
        self.lbl_summary.setText(message)
        if ok:
            QMessageBox.information(self, "Completado", message)
        else:
            QMessageBox.warning(self, "Completado con errores", message)

    def on_export(self):
        if not self.items:
            QMessageBox.information(self, "Nada que exportar", "Analiza primero para generar el plan.")
            return
        path, _ = QFileDialog.getSaveFileName(self, "Guardar plan", "plan.txt", "Texto (*.txt)")
        if not path:
            return
        self.collect_selection()
        with open(path, 'w', encoding='utf-8') as f:
            for it in self.items:
                mark = "[x]" if it.selected else "[ ]"
                line = f"{mark} {it.action:6} {it.src} -> {it.dst or ''}  // {it.reason}\n"
                f.write(line)
        QMessageBox.information(self, "Exportado", f"Plan guardado en {path}")

# ----------------- main -----------------

def main():
    app = QApplication(sys.argv)
    w = MainWindow()
    w.show()
    sys.exit(app.exec())

if __name__ == '__main__':
    main()

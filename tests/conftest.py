# tests/conftest.py
from __future__ import annotations

import importlib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"

# これだけでOK（src/young_simplex を足さない）
sys.path.insert(0, str(SRC))

# 旧来の import 互換（tests が from inequalities... などを使っているため）
sys.modules.setdefault("inequalities", importlib.import_module("young_simplex.inequalities"))
sys.modules.setdefault("blocks", importlib.import_module("young_simplex.blocks"))
sys.modules.setdefault("assets", importlib.import_module("young_simplex.assets"))
sys.modules.setdefault("verify", importlib.import_module("young_simplex.verify"))

# ここが今回guard を別名 import しても同一モジュールにする
sys.modules.setdefault("guard", importlib.import_module("young_simplex.guard"))

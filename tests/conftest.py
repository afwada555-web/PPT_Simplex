# tests/conftest.py
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"

# src 自体は常に入れる
sys.path.insert(0, str(SRC))

# さらに、src配下のどこかにある "inequalities/ blocks/ assets" の親も入れる
need = {"inequalities", "blocks", "assets"}
for pkg in sorted(need):
    for p in SRC.rglob(pkg):
        if p.is_dir():
            sys.path.insert(0, str(p.parent))
            break

# 重複を除去（順序維持）
seen = set()
new_path = []
for x in sys.path:
    if x not in seen:
        seen.add(x)
        new_path.append(x)
sys.path[:] = new_path

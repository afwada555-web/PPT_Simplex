"""Utilities for writing symbolic LaTeX snippets and index files."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict


def ensure_dir(path: Path) -> None:
    """Create *path* if missing.

    Parameters
    ----------
    path:
        Directory to create.
    """

    path.mkdir(parents=True, exist_ok=True)


def write_tex_snippet(out_dir: Path, name: str, tex: str) -> Path:
    """Write a LaTeX snippet to ``out_dir/name.tex``.

    Returns
    -------
    Path
        Path to the written snippet.
    """

    ensure_dir(out_dir)
    tex_path = out_dir / f"{name}.tex"
    tex_path.write_text(tex, encoding="utf-8")
    return tex_path


def write_symbolic_record(out_dir: Path, record: Dict[str, Any]) -> None:
    """Append a record to ``index.json`` under *out_dir*.

    The ``record`` dictionary is expected to contain ``name``, ``description``,
    ``tex_path`` and optionally ``json_payload_path``. Path values are converted
    to POSIX strings for JSON compatibility.
    """

    ensure_dir(out_dir)
    index_path = out_dir / "index.json"

    existing = []
    if index_path.exists():
        with index_path.open(encoding="utf-8") as f:
            existing = json.load(f)

    serialised: Dict[str, Any] = {}
    for key, value in record.items():
        if isinstance(value, Path):
            serialised[key] = value.as_posix()
        else:
            serialised[key] = value

    existing.append(serialised)
    with index_path.open("w", encoding="utf-8") as f:
        json.dump(existing, f, indent=2)

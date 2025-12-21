"""Compatibility wrapper for :mod:`young_simplex.guard`.

Tests import ``guard`` directly after adding ``src`` to ``sys.path``.
This module forwards the relevant symbols from the package location.
"""
from __future__ import annotations

from young_simplex.guard import *  # noqa: F401,F403

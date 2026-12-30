"""Module entrypoint ``python -m tools.uniform_cert``."""

from __future__ import annotations

from .cli import main

if __name__ == "__main__":
    raise SystemExit(main())

"""Compatibility entry point for the original two results."""
import subprocess
import sys
from pathlib import Path

for key in ("001", "002"):
    subprocess.run([sys.executable, str(Path(__file__).resolve().parents[1] / "verify.py"),
                    key, *sys.argv[1:]], check=True)

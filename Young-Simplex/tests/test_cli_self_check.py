import os
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def run_cli(extra_args: list[str]) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(REPO_ROOT / "src")
    cmd = [sys.executable, "-m", "young_simplex.cli.verify_all", *extra_args]
    return subprocess.run(
        cmd,
        cwd=REPO_ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )


def test_cli_self_check_exit_zero():
    result = run_cli(
        [
            "--cuts",
            "12|34",
            "1|234",
            "13|24",
            "--self-check",
            "--fail-fast",
            "--format",
            "json",
        ]
    )
    assert result.returncode == 0, result.stdout + result.stderr


def test_cli_falsify_only_exit_one():
    result = run_cli(
        [
            "--cuts",
            "12|34",
            "--self-check",
            "--falsify-only",
            "--fail-fast",
            "--format",
            "json",
        ]
    )
    assert result.returncode == 1, result.stdout + result.stderr

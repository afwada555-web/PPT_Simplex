#!/usr/bin/env bash
set -euo pipefail

# Capture full build output (stdout+stderr) with timestamps.
# Usage: ./build_qi4qutrit_log.sh [logfile]
LOG_FILE="${1:-build_Ppt_$(date +%Y%m%d_%H%M%S).log}"

{
  echo "=== build start: $(date "+%Y-%m-%dT%H:%M:%S%z") ==="
  echo "cwd: $(pwd)"
  echo "cmd: lake build"
  echo ""
  lake build
  echo ""
  echo "=== build end: $(date "+%Y-%m-%dT%H:%M:%S%z") ==="
} 2>&1 | tee "$LOG_FILE"

echo "saved log: $LOG_FILE"

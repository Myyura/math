#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
python3 -E -B verification/scripts/check_recognition.py --full
python3 -E -B verification/scripts/interval_degree_balances.py --atlas
python3 -E -B verification/scripts/ppds_matching19_audit.py
python3 -E -B verification/scripts/ppds_disk_audit.py

#!/usr/bin/env bash
# Check the bounded cases and the tables used in the unbounded cases.
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}"
for program in short direct replay check_six; do
    python3 -B "labelings/$program.py"
done
build=$(mktemp -d)
trap 'rm -f -- "$build/selection"; rmdir "$build"' EXIT
g++ -std=c++20 -O3 -fopenmp check_selection.cpp -o "$build/selection"
"$build/selection" --seven-short 20 labelings/selected8.txt labelings/seven-short8.txt
"$build/selection" labelings/short8.txt labelings/selected8.txt

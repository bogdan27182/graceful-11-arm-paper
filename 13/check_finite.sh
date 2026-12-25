#!/usr/bin/env bash
# The two new finite cases in Sections 4 and 6. Shared tables live in ../12.
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}"
build=$(mktemp -d)
trap 'rm -f -- "$build"/{small,short9,bank.h,selection}; rmdir "$build"' EXIT
cc -std=gnu17 -O3 labelings/small8.c -o "$build/small"
cc -std=gnu17 -O3 labelings/check_short.c -o "$build/short9"
(cd ../12/labelings && "$build/small")
zstd -dcq labelings/short9.bin.zst | "$build/short9"
python3 -B labelings/direct9.py
if [[ "$*" == "--short" ]]; then exit 0; fi
[[ $# == 0 ]]
python3 -B labelings/supply.py > "$build/bank.h"
cc -std=gnu17 -O3 -fopenmp -I"$build" labelings/selection.c -o "$build/selection"
"$build/selection" 24 | python3 -B labelings/direct9.py --selection

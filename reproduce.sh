#!/usr/bin/env bash
# Compare regenerated text with the archived results.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
mode="${1:-quick}"
case "$mode" in
  quick) sides=(3 5 7); connected=(3 5 7 9) ;;
  medium) sides=(3 5 7 11); connected=(3 5 7 9 11 13 17) ;;
  full) sides=(3 5 7 11 13); connected=(3 5 7 9 11 13 17 19) ;;
  *) echo "Usage: bash reproduce.sh [quick|medium|full]" >&2; exit 2 ;;
esac
tmp="$(mktemp -d "$PWD/prime-check.XXXXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export PYTHONDONTWRITEBYTECODE=1
check_log() {
  diff -u "$root/logs/$1" "$1"
  echo "matched $1"
}
build_run() {
  echo "Running $1 at side $2"
  "${CXX:-g++}" -O3 -std=c++17 -DSIDE="$2" "$root/$1.cpp" -o "$1"
  "./$1" > "$3"
  check_log "$3"
}
for name in seven moments; do
  python3 "$root/$name.py" > "$name.txt"
  check_log "$name.txt"
done
audits=()
for n in "${sides[@]}"; do
  build_run margins "$n" "run$n.txt"
  build_run audit "$n" "audit$n.txt"
  audits+=("audit$n.txt")
done
python3 "$root/resolve.py" "${audits[@]}" > resolutions.txt
awk -v p="${sides[-1]}" '$1 <= p' "$root/logs/resolutions.txt" > expected.txt
diff -u expected.txt resolutions.txt
echo "matched resolutions for selected primes"
for n in "${connected[@]}"; do
  build_run connected "$n" "con$n.txt"
done
echo "All checks in $mode mode matched."

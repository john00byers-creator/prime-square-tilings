#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for file in Opposite Bridge Strips Board Cutoff Symmetry Corners Reduction Main Tests
do
    echo "Checking $file.lean"
    lean -DwarningAsError=true -o "$tmp/$file.olean" "$file.lean"
done

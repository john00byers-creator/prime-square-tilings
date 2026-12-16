# Line counts in tilings of prime squares

Research draft and reproducibility materials, 16 December 2026. The question allows disconnected sets of cells and all eight square-grid orientations. The unrestricted tests here cover the odd primes through 13. The tests at 17 and 19 cover only tiles connected by shared edges. The full conjecture remains open in this work.

## Reproducing the checks

Use an x86-64 Linux machine with Bash 5, g++ supporting C++17, Python 3.9 or later and standard Unix utilities. No third-party Python packages or tile database are needed. Keep assertions enabled. From the repository root, choose one command.

| Command | Tests included |
| --- | --- |
| `bash reproduce.sh quick` | Both profile searches at 3, 5, 7, both tests of the extra pair at 7, connected searches at 3, 5, 7 and the composite control at 9 |
| `bash reproduce.sh medium` | Quick tests plus both profile searches at 11 and connected searches at 11, 13 and 17 |
| `bash reproduce.sh full` | Medium tests plus both profile searches at 13 and connected search at 19 |

The script builds in a fresh subdirectory of the current working directory, compares regenerated output with the original logs using diff, and removes its build directory on exit. For full mode allow at least 10 GB free on the working volume and 6 GB of available RAM. Use a file descriptor limit of at least 512. The full run can take many minutes. The disk-backed computation uses anonymous temporary files on the working volume. Avoid a RAM-backed working directory. Run the tests sequentially.

## How to read the logs

- `margins.cpp` produces `logs/runN.txt`. Counts use five bits per coordinate, with no carry because no attempted sum exceeds 26. A bias of 15 minus the board side makes the high bit test detect overflow. Each saved entry holds a 64-bit exact key and a 32-bit profile label with a side flag. At side 13 the omitted coordinate is determined by the total. Hashing determines the bucket only. The directed edge counts in the note come from this program.
- `audit.cpp` produces `logs/auditN.txt` using SSE2 byte operations and 42-bit signatures. This program intentionally permits false positives, so the raw edge counts can be larger. Run `python3 resolve.py logs/audit{3,5,7,11,13}.txt` in Bash for the exact verification of every reciprocal pair, stored in `logs/resolutions.txt`. The two programs may order a profile in opposite directions. Each was written for this project, with no outside verification.
- `seven.py` assigns actual cells to the sole extra profile pair and searches all placements. `moments.py` uses the same cell sets and tests second moments, the two cubic sums and checkerboard imbalance. See `logs/seven.txt` and `logs/moments.txt`.
- `connected.cpp` produces `logs/conN.txt`. Each success prints the corner tile width, height and bottom-to-top row masks in decimal with bit zero at the left. A single success at prime side N has one row with mask 2^N minus 1. Success counts are counts of accepted corner shapes, not counts of tilings. The composite control at 9 also finds the three-by-three square.
- `Prime-Square-Research.tex` contains the accompanying note. A conventional TeX Live installation with the packages listed at the top should compile it with pdflatex. The mathematical arguments reducing the problem to the enumerations are part of the result.

## Single tests

For example, to repeat the connected test at side 19 from the repository root, run

```sh
g++ -O3 -std=c++17 -DSIDE=19 connected.cpp -o connected19
./connected19 | diff -u logs/con19.txt -
```

To run just the two short Python checks at side 7, use

```sh
python3 seven.py
python3 moments.py
```

The files in logs record the original results. Matching these logs establishes reproducibility of the programs on the tested platform. Independent review of the algorithms and mathematics remains valuable.

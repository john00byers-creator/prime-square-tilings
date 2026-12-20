# Prime square tilings · OEIS A363381

**Research drafts for independent review · 20 December 2026**

Can a square of odd prime side $p$ be tiled by $p$ congruent sets of $p$ unit cells using a shape other than a straight strip? Copies may be translated, rotated by multiples of 90 degrees or reflected. The cells of a tile may even be disconnected. **The general conjecture remains open in this work.**

[Read the original paper](Prime-Square-Research.pdf) · [Reproduce the searches](REPRODUCING.md) · [Inspect the original logs](logs/) · [Read the LaTeX source](Prime-Square-Research.tex)

## Full-width tiles · 20 December 2026

Suppose a nonbar tile spans the board horizontally. **Can its two outer columns contain different numbers of cells?** The latest draft argues that each must contain exactly one cell. The argument applies at every height. For primes above 100 it uses a counting proof. For the remaining exceptions a verifier found no surviving profiles across 2,013 starting choices.

- [Opposite columns in full-width tilings](Opposite-Columns.pdf) gives the argument and lists the four remaining cases on page 8.
- [How short must a full-width tile be?](Full-Width-Tiles.pdf) excludes the maximum height by hand and the next five heights with a computer-assisted check.
- [Audit notes and reproduction guide](FULL-WIDTH.md) links the sources and explains how to rerun the checks.

Both notes are AI-generated research drafts for independent review. The equal-end case and tiles spanning neither dimension remain unresolved. We especially welcome checks of the counting argument on pages 4–5 of *Opposite columns*.

## Original searches

| Allowed tiles | Odd prime sides checked | Only successful shape |
| --- | --- | --- |
| All, including disconnected sets | 3, 5, 7, 11, 13 | Straight strip |
| Edge-connected sets, separate search | 3, 5, 7, 11, 13, 17, 19 | Straight strip |

The unrestricted calculation gives $a(11)=a(13)=1$ for [OEIS A363381](https://oeis.org/A363381), subject to review. The connected calculation leaves the unrestricted values at 17 and 19 unresolved. As a control, the [side 9 search](logs/con9.txt) also finds the three-by-three square.

## The idea

Count the tile's cells in each column, keeping any zeros between occupied columns. Do the same for the rows. Every copy contributes a shifted, possibly reversed version of one list to the board's column counts and the other list to the row counts. Both directions must give uniform coverage, with the numbers of copies using the two lists interchanged.

For side 13 the [exact search](logs/run13.txt) tested 1,352,539 possible lists up to reversal. Only the all-ones pair survives both directions after excluding bars and the orientations ruled out in Section 2. Such a tile spans the board in both directions. Any copy covering the center would force every copy to cover it, an impossibility.

For side 7 an extra pair survives. Its 68 realizations all fail a [direct tiling search](logs/seven.txt). Independently of that search, the [moment calculation](logs/moments.txt) reduces the 68 to eight, then one, then zero.

The paper also derives necessary conditions for any odd prime. In particular, neither list can read the same forwards and backwards, and a counterexample's bounding rectangle must satisfy $w+h \leq (3p+1)/2$. Sections 3 and 4 explain the determinant argument behind these restrictions.

## How to check the work

On x86-64 Linux with Bash 5, g++ and Python 3.9 or newer, run

```sh
bash reproduce.sh quick
```

This runs the small cases and checks the output against the included logs. See [reproduction instructions](REPRODUCING.md) for larger runs, hardware requirements and a guide to the programs. The two profile searches were developed in the same AI session. Independent replication is welcome.

## Questions for reviewers

1. Is there earlier work on the unrestricted cases at 11 or 13, or on the bound for the bounding rectangle?
2. Does the row replacement argument in Section 3 establish the stated restriction for every polynomial relation?
3. Can you reproduce the reciprocal pairs with an independently written program, or formalize one of the lemmas in Lean?

Please open an issue with references, a specific proof step or a reproducible example. For computational checks, include the command, compiler version and board side.

## Provenance

This project investigates Andrew Young's conjecture as recorded in [OEIS A363381](https://oeis.org/A363381) and [Left to Solve](https://lefttosolve.com/p/oeis-a363381). The draft builds on [Vamshi Jandhyala's polynomial argument](https://vamshij.com/research/prime-squares-half-turns/) and [Jinhyeok Yun's orientation determinant work](https://github.com/lefttosolve2/open-math-agents/pull/148130). A [MathOverflow discussion](https://mathoverflow.net/questions/487157) concerns the connected version.

OpenAI ChatGPT/Codex generated the mathematical arguments, wrote and ran the search code, and prepared the manuscript in response to a user-directed investigation. The logs are outputs of those runs. No independent human verification, formal proof, priority or peer review is claimed.

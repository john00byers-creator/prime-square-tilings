# Opposite columns from two scans

[Read the proof](../Two-Scan-Proof.pdf) · [Inspect the theorem](Main.lean) · [Download the complete project](../Opposite-Columns-Geometry.zip)

For prime $p > 100$, if a tile spans the full width of the square, its first and last columns must each contain exactly one cell. The theorem allows disconnected tiles, reflections, quarter turns and any height.

## Reproduce the proof

Use Lean 4.19.0 and a POSIX shell. From this directory run

```sh
sh check.sh
```

The script builds all ten modules in a fresh temporary directory using only Lean’s standard library. Compare the output with [check.txt](check.txt). The axiom report for `Opposite.full_width` lists only `propext`, `Classical.choice` and `Quot.sound`.

## Where to review the argument

- [Main.lean](Main.lean) states the theorem. [Strips.lean](Strips.lean) and [Board.lean](Board.lean) encode the placements. Each copy has a spanning axis, two directions and an offset along the short axis. The partition hypothesis requires exact coverage of every cell.
- [Symmetry.lean](Symmetry.lean), [Corners.lean](Corners.lean) and [Reduction.lean](Reduction.lean) restrict the possible boundary contributions.
- [Bridge.lean](Bridge.lean) eliminates the forward short profile using the two column scans. [Cutoff.lean](Cutoff.lean) combines the geometry with the counting lemmas in [Opposite.lean](Opposite.lean).
- [Tests.lean](Tests.lean) checks a family of bar tilings. The [LaTeX source](Two-Scan-Proof.tex) gives the mathematical argument.

The finite search for smaller primes is separate. The full conjecture remains open in this project. Independent review of the geometric encoding is especially welcome.

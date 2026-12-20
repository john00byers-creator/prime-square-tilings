# Full-width tilings · review guide

**20 December 2026.** These AI-generated drafts concern a hypothetical nonbar tile whose bounding rectangle has width equal to the prime side of the board. Rotations, reflections and disconnected tiles are allowed. Both drafts need independent review.

## What to read first

[Opposite columns](Opposite-Columns.pdf) ([source](Opposite-Columns.tex)) argues that **each outer column must contain exactly one cell**, at any height. For primes above 100 the unequal-end exclusion is by hand. Below 100 it uses a finite check. Pages 6–8 reduce the remaining equal-end branch to four necessary cases. They do not establish existence.

[Full-width tiles](Full-Width-Tiles.pdf) ([source](Full-Width-Tiles.tex)) gives two hand arguments at maximum height and a computer-assisted exclusion of the next five heights. The resulting proposed bound for a nonbar of full width is $h \leq (p-11)/2$. The two papers overlap on unequal ends. The earlier height bounds still matter for equal ends.

## Audit of the unequal-end argument

1. **Scan conventions.** A right-hand start presenting the first short end is a reversed placement when viewed from the left. Thus its indicator is the reversal of J. Expanding the third-column replacement in equation (2) symbolically gave the stated signs. Reversing the identity and substituting into the vertical count cancels the mixed GJ terms in equation (3).
2. **First deficient pair.** The pair sum cannot be zero because neither orientation could cover the corresponding diagonal cell. Before the first sum below three, one side has zero short contribution and its opposite requires c. Thus there is at most one of the four vertical start indicators per depth. The top horizontal copy covers all top cells of the zero sides, bounding their number by c.
3. **Distinct positions.** A match at depth r pairs positions summing to r. Only position r could carry multiple flags, and its only partner is position zero with one flag. Negative differences cannot use position r at all. The earlier matches produced by crossing selected pairs are distinct ordered pairs even if several share a sum. Count them with multiplicity.
4. **Small weights.** The nonzero residue argument requires c at least three. The finite program includes one and two. The equal-weight exceptions and side three are handled in the text.

No fatal error surfaced in this self-audit. It is not an outside review or formal verification.

## Reproduce the computations

Use C++17, Python 3.10 or later, and assertions enabled. Run from the repository root. Compare every output with the committed log. A successful diff is silent.

```sh
set -e
g++ -O3 -std=c++17 exception_check.cpp -o /tmp/prime-exceptions
/tmp/prime-exceptions > /tmp/prime-exceptions.txt
diff -u exception-results.txt /tmp/prime-exceptions.txt
```

The four columns are prime, initial parameter choices, recursive calls and surviving profiles. The 23 primes from 5 through 97 give 2,013 starting choices and 1,426,763,651 calls. No complete profiles survived. This is a count of visits to partial states, not distinct tile arrangements. The code uses the four remainders on page 5. It enforces agreement when scans meet, counts the middle row once and reverses mask bits at opposite offsets. It does not use the new congruence to prune the finite search.

### Separate cross-check

```sh
python3 prefix.py > /tmp/prime-prefix.txt
diff -u prefix.txt /tmp/prime-prefix.txt
g++ -O3 -std=c++17 alternate.cpp -o /tmp/prime-alternate
/tmp/prime-alternate 53 > /tmp/prime-alternate.txt
diff -u alternate.txt /tmp/prime-alternate.txt
```

For $c \leq 11$ the bound $p \leq 5c$ leaves primes through 53. The alternate program tries short counts first and decodes the start masks. It puts the larger short endpoint first and reverses the row scan if necessary, taking the larger of the two possible forward counts. Its variable c denotes the larger endpoint, so the cutoff uses $3n-p$ directly. A zero in the initial column means there were no admissible starting choices at that prime.

For c from 12 through 20 only negative differences remain. Equations (4) and (5) leave $(r,k)$ equal to $(13,4),(14,4),(17,5),(20,6)$. The Python program chooses k disjoint G matches with positions summing to r, then tries the remaining flags at earlier depths. At each depth the already fixed products determine whether a J flag is required because the reversed J indicator at zero is one. Two more positions for another G match would violate the earlier-match capacity. A J match at r would therefore defeat the required difference. The six completed prefixes in the second row all fail this last test. This check uses the same mathematical reduction and was developed in the same project.

### Height bounds

```sh
python3 layers.py > /tmp/prime-layers.txt
diff -u height-symbolic.txt /tmp/prime-layers.txt
g++ -O3 -std=c++17 span.cpp -o /tmp/prime-height
/tmp/prime-height 67 > /tmp/prime-height.txt
diff -u height-small.txt /tmp/prime-height.txt
```

The Python check covers primes above 67. It tracks exact linear forms and tests for exceptional prime denominators. The C++ check covers primes 5 through 67. Both refer only to the five specified heights below the maximum. Changing the symbolic depth or cutoff requires rechecking overlap assumptions.

## Prior work and open questions

[OEIS A363381](https://oeis.org/A363381) gives the pattern problem. [Left to Solve](https://lefttosolve.com/p/oeis-a363381) lists reductions including Jinhyeok Yun's contribution. [Vamshi Jandhyala](https://vamshij.com/research/prime-squares-half-turns/) proves two restricted orientation cases without requiring connectivity. The [MathOverflow question](https://mathoverflow.net/questions/487157) concerns connected tiles. The targeted search on 20 December 2026 found no matching outer-column theorem in those sources. It does not establish priority.

The next target is the four rows of the table on page 8 of Opposite columns. The first unequal pair must contain an empty column. Can the mirrored starts before that pair force a second capacity contradiction? Tiles spanning neither dimension remain outside both notes.

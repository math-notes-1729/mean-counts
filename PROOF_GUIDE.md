# A guide to checking the argument

The [PDF](output/pdf/averages.pdf) contains the proofs. The table locates the nine numbered results and distinguishes the steps checked by finite computations from the estimates that require analysis. The labels are searchable in the [source](averages.tex).

| Result | Source label | Argument to inspect |
|---|---|---|
| Theorem 1.1 | `th:order` | Scaling is pointwise in the prime. Sections 3–5 prove the order estimate. Sections 6–8 supply the additional limsup bound. The lower bound for numerator four is external. |
| Theorem 1.2 | `th:rat` | Separate the two real volumes from the common local product. For unrestricted Type II the factor at each prime dividing the numerator changes. |
| Proposition 2.1 | `prop:formal` | Recover the unique tuple from the gcd of the last two denominators. Count ties once. The scaling injection preserves coprimality because any Type I solution forces coprimality of numerator and denominator. |
| Theorem 3.1 | `th:J` | The short-column calculation separates the aligned frequencies. At the critical length the comparison must include all outputs. Positivity for a majorant at that length then controls collisions at longer lengths. |
| Lemma 5.1 | `balanced` | Check the box scales, the occupied prime groups and the exceptional smooth part. Each pair can have its own window. |
| Lemma 7.1 | `cal` | Fix the measured label cut, estimate the rough count in both parametrizations and control the strips before identifying the local product. |
| Theorem 9.1 | `th:marks` | The six marks count distinct prime divisors. The seventh mark, for the denominator, occurs only in the integer law. In the whole prime region the upper and lower bounds concern every subsequential weak limit. |
| Lemma 9.2 | `lem:markpower` | The separation from equal complementary factors is common to all three ranges. The modulus bound and the power saving use the same small exponent. |
| Lemma 9.3 | `lem:marktransfer` | Keep repeated primes and overlapping divisibility tests. Bound absolute weights before summing the errors. The prime estimate uses the stated distribution range and an independent integer rounding bound. |

## Four checks that affect the conclusions

**Primitive output.** At the critical length the sum over all outputs controls the high centres. In the last step of Theorem 3.1 primitivity reduces the finite Ramanujan sum to a Möbius value. Removing this restriction from the theorem would change the main term.

**Geometry of the cut.** Fix a box strictly inside the region for line (i) of Section 7. The set of possible first coordinates $\log a/\log X$ for integers $X\ge2,a\ge1$ is countable. Cover it by an open set of length less than half the width of the box. The product of the remaining closed part of that side with the other two sides is compact and has positive volume. It sees no such labels when $X$ is integral. Lemma 7.1 uses fixed compact polytopes. The strip estimate in its proof works after division by $XV(z)L^3$, which is essential when $V(z)$ tends to zero.

**Order of the factors.** Put $X=P^{16}, A=P,D_0=P^8,F=P^6$ with dyadic $P\ge4$. The first linear comparison alone permits these scales. Yet $1+a^2D<1+8P^{10}<P^{12}\le t^2$ throughout the box. Thus $t$ cannot be the smaller factor. The common separation condition in Lemma 9.2 excludes this case.

**Two distribution levels.** The interval estimate in Section 7 uses the two endpoints below exponent $1/2$. The level-one assertion is an extra assumption for the asymptotic there. The unconditional limsup in Section 8 uses the sieve and a piecewise majorant. The concentration argument in Section 9 takes the limit in the sample size before exhausting the interior by increasingly thin pieces.

## What the programs test

Use `python -B -S -X utf8 verify.py` from the repository root. All ranges are specified in the linked programs. The [reference output](CHECKS.txt) reports counts with multiplicity.

| Programs | Test and limitation |
|---|---|
| [Coordinates](checks/check_rows.py) and [complementary factors](checks/check_first_bridge.py) | Direct enumeration and two orientations of the factor search, including ties and negative controls. See the [range and counterexamples](checks/FIRST_BRIDGE.md). |
| [Energy](checks/check_energy.py) and [joint phases](checks/check_joint.py) | Exact phase histograms, cancellation, lattice grids and orbit fibres. These do not bound the Fourier tails. |
| [Residue rings and lifts](checks/check_local.py) | Compare the two local sets at every residue, test the inverse maps and compare inclusion-exclusion with direct unit-class counts. Includes the zero-weight cases and the strict final decimal comparison. |
| [Marked rows](checks/check_marks.py) | Compare test events at small primes and recover rows from the seven families. The asymptotic characteristic-function argument is separate. |
| [Tetrahedra](checks/integrate.py) and [slices](checks/layers.py) | Compare the rational and prime-logarithm coefficients after two geometric decompositions. The slice program imports the first program for the final comparison. |
| [Rational recalculation](checks/constant_exact.py) and [geometric cross-check](checks/check_layers.py) | Reconstruct the integral separately, check the [recorded cubic table](checks/constant_exact.txt) on the slabs, then bound logarithms and the zeta value. |

## Review scope

Project-internal AI checks separately examined the matrix estimate, order estimate, integer ratio, explicit constant and distribution arguments. An earlier check of the power range found the empty-box example above. A later check of Section 7 required precision about the geometry of the cut and the rough-count normalization. The current text incorporates both corrections. These were targeted readings of specific arguments across drafts. The [review notes](REVIEW.md) describe the subsequent reading of the whole paper and its limitations.

See the [reference notes](SOURCES.md) for the inputs taken from the literature. No priority claim is inferred from the search.

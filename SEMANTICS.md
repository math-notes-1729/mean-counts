# What the Lean files prove

The [paper](averages.tex) is the main argument. The optional Lean library proves selected statements, including some steps for which the proof on paper follows a different route. The library was developed alongside earlier drafts. This table identifies its scope in the present paper. **None of the four main theorems has a complete end-to-end formal proof here.**

## Reproduce the checks

Use Python 3.10 or later with the standard library and the [pinned Lean version](lean-toolchain), Lean 4.36.0. No Mathlib or downloaded project packages are needed. From the repository root run

```sh
python -B -S -X utf8 verify.py --manifest-only
python -B -S -X utf8 formal/check.py --lean /path/to/lean --jobs 4
```

Replace the path with the Lean executable. If `lean` on PATH already selects that version, omit `--lean /path/to/lean`. Use `--jobs 1` on machines with little memory. The checker creates a temporary build directory, so the source directory must be writable. A short checkout path is helpful on Windows.

The [checker](formal/check.py) verifies [source hashes](formal/SOURCE.sha256), compiles the local dependency graph, runs examples and tests selected interpretations against independent computations. It also imports the proof modules together and inspects the axiom dependencies of their theorems, including internally generated declarations. The accepted axioms are `propext`, `Classical.choice` and `Quot.sound`. Compare the end of the [reference log](formal/CHECK.txt). Declaration counts include auxiliary lemmas and generated results. They do not measure completion of the manuscript.

## Statement map

| Paper | What to inspect | What remains outside this check |
|---|---|---|
| Theorem 1.1 | [MeanReduction](formal/MeanReduction.lean) handles maximization and summation given `AnalyticInputs`. [PrimeEndpoint](formal/PrimeEndpoint.lean) proves an implication to the numerical bound. | The estimates for the original prime sums and the external lower bound. Verifying a strict decimal comparison alone cannot establish the limsup. |
| Theorem 1.2 | [IntegralMean](formal/IntegralMean.lean) proves `reduced`, `unrestricted` and `product_limit` for Type II. [FirstReduction](formal/FirstReduction.lean) gives the Type I reduction. | Two estimates in [MiddleRows](formal/MiddleRows.lean) for Type I. The ratios involve both types. |
| Proposition 2.1 | [TypeI](formal/TypeI.lean) proves `ordered_labels` and `typeI_injection` for the original solutions. The label uses $D=md$. [TypeII](formal/TypeII.lean) treats the other coordinates. | The subsequent estimates for the numbers of labels are separate. |
| Theorem 3.1 | [CubeConclusion](formal/CubeConclusion.lean) treats the low part with primitive outputs. [Cubic](formal/Cubic.lean) and [Orbit](formal/Orbit.lean) give algebraic steps. | The full Fourier estimates, lattice error and critical and long columns. |
| Lemma 5.1 | [LogEnvelope](formal/LogEnvelope.lean) proves the divisor-window saving for the box scales used here. [PaperWindow](formal/PaperWindow.lean) derives the area bound from a Type I row and proves two formulations of the window equivalent. | The real interpretation of the rational inequalities is explained below. The lemma is used with polynomially bounded sides. |
| Lemma 7.1 | [Progressions](formal/Progressions.lean) handles congruences. [PrimeRows](formal/PrimeRows.lean) treats weighted interval estimates with explicit inputs. | Calibration on the fixed interior polytopes, including the change of coordinates, the rough counts and the limiting volume. |
| Theorem 9.1 | [Marks](formal/Marks.lean) and [WickWords](formal/WickWords.lean) treat the local model and finite moments. | Transfer to the actual samples and the weak-limit arguments, including tightness on the full prime region. |
| Lemma 9.2 | [OrderGuard](formal/OrderGuard.lean) checks the order restriction on the complementary factors. | The uniform power range with all of the marks imposed. |
| Lemma 9.3 | [LabelLift](formal/LabelLift.lean) and [LabelTable](formal/LabelTable.lean) bound multiplicities for three families. | The remaining families, the actual weight estimates for the blocks and the prime-distribution input. |

## Three interpretation checks

**Integer means.** For positive $m,q$ and $\gcd(m,q,r)=1$, the Type II reduced sample uses the residue class and coprimality. The leading coefficient is $\mathcal C(m;q,r)/(4mq)$. Without either restriction the coefficient is $\mathcal C(1;1,0)/(4m)$. The numerator still occurs in the denominator of this expression. Read the definition of `Mean` before the two theorems in [IntegralMean](formal/IntegralMean.lean). The integer cutoff, product cutoff and mesh refinement have a common threshold and may increase independently. The formal statements use rational approximations. Passing from integer $N$ to a real $X$ uses $N=\lfloor X\rfloor$, the identical counting set and $N\log^3N\sim X\log^3X$.

**Short windows.** The selector may depend on both box coordinates as well as the divisor. The ratio test compares divisors within a single selection. It imposes no common interval on the whole box. The power saving uses exponent $999/1000$. For the logarithm, [IntegralLog](formal/IntegralLog.lean) uses right and left sums of $1/t$ on a mesh of step $1/s$. At a positive integer $n$, these bound $\log n$ from below and above and differ by $(1-1/n)/s$. This explains the rational formulation. It is a mathematical interpretation, separate from the Lean run.

To apply `on_boxes` to a real cutoff $x$, use $X=\lfloor x\rfloor$ and $Y=\lceil x\rceil$. Round the two lower edges up to $A,B$. The integer lengths are at most $A+1,B+1$. The polynomial size restriction implies the binary length condition for a fixed constant. The lower bound on the logarithms of the edges implies `Fits` by rounding the left side down and the right side up on each mesh. For width at most $c(\log x)^{1/3}$, take an integer $W\ge c^3$ in `Chosen`. Cubing the positive part of the lower-minus-upper logarithm difference gives at most $W\log Y$. The output is $S^{1000}\le (256AB)^{1000}R_r(X)^{999}$ for every mesh $r$, where $R_r$ is the lower sum. Since $R_r(X)\le\log x$, taking roots gives the paper's bound. Rounding the edges changes the area by at most a fixed factor.

**Label multiplicity.** For lines (ii), (v), (vi) of the progression table, distinct triples give products $macf=M$, $made=M$, $macd=M+1$, respectively. The first two coordinates determine the third. This bounds the number by $\tau(M)^2$ in the first two cases and by $\tau(M+1)^2$ in the last. Residues or weights expanded from a single triple may repeat. The [tests](formal/label_tests.py) exercise that distinction and check that changing the last shift to $M+2$ breaks the asserted type. The prefix estimate in [PublicPrefix](formal/PublicPrefix.lean) remains a hypothesis where it is used.

For the ordinary proof and the separate finite calculations see the [proof guide](PROOF_GUIDE.md). Neither compilation nor an example decides whether an encoded statement has exactly the intended mathematical interpretation.

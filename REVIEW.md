# Review notes for the working paper

The [current PDF](output/pdf/averages.pdf) is version 2.3.1-rc.4. Its [source](averages.tex) has SHA-256 `8d0961d3fd2d25fdf99176ae9a950374241ffcc5bef6dca4646c676f065b1a42`. The abstract, mathematical text through Appendix A and bibliography are unchanged from 2.3.1-rc.2. Version 2.3.1-rc.3 expanded the disclosure and correction instructions. Version 2.3.1-rc.4 adds keywords and citation records. The review below concerns earlier versions. No new full mathematical review was performed for this edition.

## Scope of the AI review

The full reading covered version 2.3.1-rc.1, source SHA-256 `9d736a0457e99a9328c4c2fdeaf50169500e80c9894188383d43bbd16ff455cc`.

A separate AI session within the project was asked to reconstruct the arguments from the frozen text and to look for counterexamples, missing hypotheses and losses in the estimates. It used the same model family as the drafting session and had reviewed selected parts of earlier drafts. Shared assumptions and correlated mistakes are possible. There has been no human peer review. The [source notes](SOURCES.md) record the external results used without independent proofs here.

## Outcome and correction

A reading of Sections 1–9 and the appendix found no error requiring a change to any of the nine numbered statements, subject to the [external inputs](SOURCES.md). The review identified one missing qualification in the explanation of the progression table. A second pass in the same session checked the changes to the manuscript in 2.3.1-rc.2. The source of 2.3.1-rc.2 has SHA-256 `b15d01cc419b099ec919410760b7211bb12a8aacfc383379545afcc5db6bb9b8`. The numbered statements are unchanged.

**Section 7, lines (v) and (vii) of the table.** The Type II coordinates alone allow $m=4$, $a=d=1$, $c=e=2$, giving $b=3$ and $n=10$. Here $\gcd(m,e)=2$. The inference requires $\gcd(m,n)=1$ because $n=mabd-e$ gives $\gcd(m,e)=\gcd(m,n)$. This holds for primes $n>m$ and for the rough sample after its small-prime cutoff exceeds $m$. The revised text makes the restriction explicit. This example does not contradict the prime result.

The manuscript review did not reprove external theorems, run the bundled software or establish priority. The source comparisons, executable checks and formal replay are documented separately. A reader can test the most sensitive parts of the argument as follows.

## Checks that can change the result

| Location | Test | Why it matters |
|---|---|---|
| Sections 1–2 | Keep the distinguished position fixed, handle ties once and check coprimality after scaling. | Maximization takes place separately at each prime. A lower bound on the sum cannot imply positivity at each prime. |
| Section 3 | At the critical length include all outputs in the comparison. Sum in the residue class of the column before taking absolute values. Reimpose primitivity for the final Ramanujan sum. | Projecting too early loses the positive comparison used for the longer columns. |
| Sections 3–6 | Retain the short-column loss $1+B/T^2$ in the squared error as well as the multiplicity loss $1+S/U$. Apply the short-column estimate only with $\rho\ll T$. | Both losses enter the exponent used when moving between the two linear ranges. |
| Sections 5–6 | Check the box bounds before using the divisor average. Track which local factors change when the coprimality restriction is dropped. | The ratio $10/3$ for the reduced sample becomes $5/2$ at $m=4$ in the unrestricted sample. |
| Section 7 | Use fixed compact polytopes inside the domain, the specified label cuts and the normalization $XV(z)L^3$ for strips in the rough count. | The approximation would fail for arbitrary compact sets. The level-one hypothesis belongs only to the conditional asymptotic. |
| Section 8 | Recalculate the two integrals by a separate subdivision and compare coefficients before rounding. | The decimal bound also depends on the analytic majorants. |
| Section 9 | Keep the separation of the smaller factor in all three ranges, and allow repeated primes and overlapping divisibility events. Take fixed moments on each interior piece before exhausting the domain. | The Gaussian limit on the prime subregion does not establish the same limit throughout the domain. |

The reviewing AI session recalculated the Section 8 integrals and found 32 and 6 positive-volume cells for Types I and II. The respective volumes were $5/12$ and $1/8$, with unit-density parts $23/192$ and $11/192$. The coefficients in the rational and prime-logarithm expressions agreed with the paper. Using the coarser rational bounds of Appendix A gives a quotient below $3.976483773$, enough for the stated strict inequality. The [finite-check log](CHECKS.txt) records the bundled computations.

See the [proof guide](PROOF_GUIDE.md) for a path through the nine numbered results and the [Lean statement map](SEMANTICS.md) for the limits of formal verification. Mathematical criticism is particularly useful if it identifies the first unjustified implication, the parameter range and the dependence of any implicit constant.

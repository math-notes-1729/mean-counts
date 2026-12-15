# Changes in 2.3.1-rc.4

* The [paper](output/pdf/averages.pdf) now includes subject keywords and citation guidance. The [overview](README.md) describes the connection with the Erdős–Straus equation in English and Chinese.
* The [BibTeX](CITATION.bib), [RIS](citation.ris) and [CSL-JSON](citation.csl.json) records cite the anonymous manuscript by title and version. The manuscript date identifies this version.
* The abstract, Sections 1–9, Appendix A and bibliography are unchanged. This revision does not add mathematical claims, formal proofs or peer review.

## Changes in 2.3.1-rc.3

* The [paper](output/pdf/averages.pdf) now states its review status and the extent of AI involvement on the first page. Page 36 describes the contributions, tools and limits of verification by section.
* The [project notes](README.md) identify who maintains the correction record and how to [report an error or missing attribution](https://github.com/math-notes-1729/mean-counts/issues). The [review history](REVIEW.md) identifies the exact drafts that were checked.
* The abstract, Sections 1–9, Appendix A and references have the same text as in 2.3.1-rc.2. The finite checks and partial Lean proofs are unchanged. This revision adds no new mathematical verification by a human or peer reviewer.

## Correction record

Reports should identify the version, the affected result or source and the reason for concern. Confirmed corrections will identify the affected versions and the first version containing the fix. An unresolved gap or a withdrawal will be identified here and on the repository front page, with the reason and the status of the affected conclusions.

## Changes in 2.3.1-rc.2

* Section 7 states the coprimality condition needed for two Type II progressions. A [counterexample to the unrestricted inference](REVIEW.md) explains why the condition matters.
* Section 6 specifies which integer tuples are counted and spells out the losses for short columns. Section 7 specifies the range of the discrepancy sum. Section 9 identifies the seven parameter positions in the common-prime argument.
* All nine numbered statements agree with 2.3.1-rc.1. The disclosure on verification now distinguishes the full reading of that version from the check of subsequent changes.

## Changes in 2.3.1-rc.1

This edition presents the paper and finite checks independently of the partial formalization. The source and the PDF use the same version. The four main theorem statements and the numerical upper bound are unchanged from manuscript 2.3.0.

* Section 3 spells out the large-divisor part of the lattice error and the order of orthogonality and absolute values in the long-column argument.
* Section 5 states the polynomial bound on the box scales in Lemma 5.1. The character estimate separates the first convolution from the final positive summation.
* Section 7 specifies fixed compact polytopes and the label cut. It gives the weighted strip estimate at the scale of the rough count, including pieces that cross a change of variables. It treats the unconditional density bound locally.
* Sections 7 and 9 share a divisor-moment bound. Squaring the two divisor choices in the marked count and applying Cauchy explains the fifth divisor weight.
* Appendix A gives the dependency path and the finite verification procedure. The local test now exercises the residue bijection over prime powers and checks the progression weights by direct enumeration.

The narrower description of the pieces in Lemma 7.1 matters. A compact set can have positive volume and miss every label along an infinite sequence of scales. The [proof guide](PROOF_GUIDE.md) explains this restriction and the domain of each theorem.

## Materials distributed with this edition

The optional [Lean library](SEMANTICS.md) combines the earlier supporting proofs and the subsequent triple-label estimates in a single replay. The [review notes](REVIEW.md) describe the checks on the manuscript. The PDF, LaTeX source and ten finite checks can be used on their own.

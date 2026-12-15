# Mean counts of Egyptian fractions over prime and integer denominators

**Working paper 2.3.1-rc.4 · 16 December 2026**

**For critical review.** AI systems in OpenAI Codex developed the main mathematical arguments and drafted the manuscript under human direction. No human has verified the proofs in full. The work has not been peer reviewed. [Lean covers selected steps](SEMANTICS.md) in the argument.

[Read the paper (PDF, 36 pages)](output/pdf/averages.pdf) · [Cite this version](CITATION.bib) · [LaTeX](averages.tex) · [Proof guide](PROOF_GUIDE.md) · [Dependencies and sources](SOURCES.md) · [Finite checks](CHECKS.txt) · [Lean coverage](SEMANTICS.md) · [Review notes](REVIEW.md)

## The Erdős–Straus equation and mean counts

For a prime denominator $p$, how many ordered triples of positive integers solve $4/p = 1/x + 1/y + 1/z$? This is the counting question behind the **Erdős–Straus conjecture** (also spelled Erdos-Straus). The conjecture asks for a solution for every integer denominator $n \ge 2$. This paper studies averages.

For a general numerator $m$ and denominator $n$, we count representations of $m/n$ by three unit fractions. In Type I, $n$ divides $x$ and is coprime to both $y$ and $z$. In Type II, $n$ divides $y$ and $z$ and is coprime to $x$.

For the first type the paper gives an argument for
$$
  \sum_{p\le X}\max_{m\ge1} F_{\mathrm I}(m,p) \ll X(\log X)^2.
$$
At numerator four this would remove the extra double logarithm $\log\log X$ in the upper bound of [Elsholtz and Tao](https://arxiv.org/pdf/1107.1010v6#page=4). The numerator may be chosen separately at each prime. An average count does not decide whether every prime admits a representation. **The Erdős–Straus conjecture remains open in this work.**

The proposed improvement to the Elsholtz–Tao Type I bound uses a mean square for symmetric matrices to control the range of short progressions. The paper also studies integer denominators and the distribution of prime factors.

**中文摘要**　本文研究埃及分数与埃尔德什–施特劳斯方程的解数均值。对素数分母 $p$，文稿尝试去掉 Elsholtz 和 Tao 所得 I 型解数总和上界中的双对数因子。该均值估计不能证明每个大于等于 2 的分母都有解。主要论证及文稿由 AI 在人类指导下完成，尚未经完整人工核验或同行评审，Lean 仅覆盖部分步骤。

## Reading the results

| Question | Where to look | Scope |
|---|---|---|
| How does the argument handle short progressions? | Sections 2–5 | Scaling, a symmetric matrix mean square, an upper sieve and a short divisor window |
| Why do the two integer samples differ? | Sections 2 and 6 | A common local density and volumes $5/12$ and $1/8$. The reduced ratio is $10/3$. With no reduction and $m=4$ it is $5/2$. |
| What does the prime bound measure? | Sections 7–8 | A proposed strict upper bound $3.976484$ on the normalized limsup for all ordered solutions at numerator four. The separate asymptotic in Section 7 assumes level-one distribution. |
| Which sample has a Gaussian limit? | Section 9 | Odd integer denominators and a region of the prime sample. For the full prime sample only tightness and bounds on subsequential limits are claimed. |

## How to cite this version

*Mean counts of Egyptian fractions over prime and integer denominators.* Working paper 2.3.1-rc.4, 16 December 2026. https://github.com/math-notes-1729/mean-counts

[BibTeX](CITATION.bib) · [RIS](citation.ris) · [CSL-JSON](citation.csl.json) · [Changes and corrections](CHANGES.md)

This manuscript is anonymous. Start the reference with the title and keep the version number. Math Notes 1729 is the project name. The date identifies the manuscript version. For a specific result, include the theorem or section number.

<details>
<summary>Copy BibTeX or check the PDF fingerprint</summary>

```bibtex
@misc{MeanCounts2026rc4,
  key          = {Mean counts},
  title        = {Mean counts of {Egyptian} fractions over prime and integer denominators},
  howpublished = {Working paper, version 2.3.1-rc.4},
  year         = {2026},
  month        = dec,
  date         = {2026-12-16},
  version      = {2.3.1-rc.4},
  url          = {https://github.com/math-notes-1729/mean-counts},
  note         = {Anonymous manuscript. {AI}-assisted. Not peer reviewed.}
}
```

SHA-256 of the 36-page PDF is `ab352e6cf8e8c12e6583710c9738af0b3b44960d4a5b68cebdfcbb6ad2feef70`.

</details>

## Reproduce the finite checks

Use Python 3.10 or newer with the standard library and assertions enabled. From the directory containing this file run

```sh
python -B -S -X utf8 verify.py
```

The command checks the [file digests](SHA256SUMS), manuscript references and ten programs. It does not download anything. The [recorded output](CHECKS.txt) includes the two integral evaluations, an independent rational calculation and finite tests of the label maps. Sections 7–8 derive the analytic inequalities that lead to these integrals. Finite tests cannot establish those uniform estimates. For a quick integrity check add `--manifest-only`.

To build the paper with Tectonic 0.17.0, create a separate output folder and run the following command. Tectonic may need its TeX resources on the first run.

```sh
mkdir build
tectonic --untrusted --outdir build averages.tex
```

The digest in this release identifies the supplied PDF. Another TeX installation can produce different bytes. For navigation and the precise scope of the tests, see the [proof guide](PROOF_GUIDE.md).

## Optional Lean proofs

The [statement map](SEMANTICS.md) gives a row for every numbered result. In particular, see the Type I coordinates and scaling, the short divisor window, and the two Type II integer means. The four main theorems each still have steps outside the formal proof. The finite checks above need only Python.

With the [pinned Lean version](lean-toolchain) on PATH, run

```sh
python -B -S -X utf8 formal/check.py --jobs 4
```

The [reference log](formal/CHECK.txt) records the clean build, tests of the encodings and axiom checks. The source files require no Mathlib.

## Contributions and review

Math Notes 1729 is the project name. The human maintainer chose the research problem, set priorities, requested checks of the mathematics and references, and takes responsibility for release decisions and the correction record. A GitHub App uploads the files.

The [disclosure on page 36 of the PDF](output/pdf/averages.pdf#page=36) identifies the AI work in each section. The [review notes](REVIEW.md) distinguish the reading of an earlier draft by another AI session from the later check of revisions. Both sessions used the same model family and could have missed the same error. The [source notes](SOURCES.md) identify the results used from the literature. We make no claim of priority.

## Corrections and attribution

Please [open a GitHub issue](https://github.com/math-notes-1729/mean-counts/issues) with the version, section and first step you dispute. For a possible missing attribution, include the source and the matching result. A short counterexample or an explanation of which estimate needs stronger uniformity is especially helpful.

The maintainer records confirmed errors, affected statements and fixes in the [change log](CHANGES.md). If a gap leaves a claim unsupported, the log and this page will flag it until it is resolved. A withdrawal will identify the affected version and explain why the claim was withdrawn.

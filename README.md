# A Sharp Trace Criterion for Finite-State Approximation of Stochastic Matrix Products

[Helin Zhao](https://orcid.org/0009-0009-9979-1722)<br>
Beijing Starixs Technology Co., Ltd.

[Read the paper](RegularApproximation.pdf) · [LaTeX source](paper/main.tex) · [Python implementation](code/README.md) · [Lean proofs](lean/README.md)

How much of a stochastic matrix product must a finite machine be able to estimate? Start uniformly at random, follow the transitions specified by the input word, and ask whether you return to the starting state. The return probability is the trace of the product divided by the number of states.

**[Theorem 1.2](paper/intro.tex)** shows that the following are equivalent for any finite table of stochastic matrices.

* For every positive accuracy, a deterministic finite machine can approximate all entries of every product simultaneously.
* One deterministic finite machine can estimate the trace with uniform error strictly below $1/2$.
* The table is leaktight.

Equivalently, the average return probability on $d$ states needs a uniform error below $1/(2d)$. A different machine can be used at each matrix accuracy. For instance, if each letter resets to a different distribution, the trace of every nonempty product is one. The machine can still recover the product by remembering the last letter.

**The uniform margin is necessary.** In [Example 1.4](paper/intro.tex), a table with three states and two letters admits a finite trace estimate with error strictly less than $1/2$ on every word separately. The supremum of the errors is $1/2$. No finite machine improves that supremum, and uniform matrix approximation fails.

[Theorem 4.4](paper/spectral.tex) connects the criterion to a uniform spectral gap for all nonperipheral eigenvalues and to continuity of the factorial-power limit. The existence of a gap depends only on the zero patterns of the letters. The gap size can change with their probabilities.

For any initial distribution and accepting set, the forward implication yields a regular language that accepts all words of value at least $x+y$ and rejects all words of value at most $x$, for $y>0$. This answers the leaktight case of the question on [page 14:4 of Chadha, Sistla and Viswanathan, CSL 2018](https://drops.dagstuhl.de/storage/00lipics/lipics-vol119-csl2018/LIPIcs.CSL.2018.14/LIPIcs.CSL.2018.14.pdf#page=4). A single acceptance test can miss a leak, for instance when the accepting set is empty.

## Reading guide

| Location | Result |
| --- | --- |
| [Sections 1–2](paper/intro.tex) | The sharp trace criterion, threshold separation, examples and the [extended Markov monoid](paper/algebra.tex) |
| [Section 3](paper/approximation.tex) | A finite regular cover with common support-preserving subsequence representatives of polylogarithmic length in the inverse accuracy |
| [Section 4](paper/spectral.tex) | Counting closed classes, indistinguishable powers, the spectral gap, continuity and fixed diagonal tests |
| [Section 5](paper/consequences.tex) | Polynomial closure, star-free languages under an aperiodicity assumption, value bounds and profinite extension |
| [Section 6](paper/states.tex) | State costs of estimating a matrix, estimating a probability and separating a threshold |
| [Section 7](paper/discussion.tex) | Scope, state counts and the higher-dimensional question |
| [Appendix A](paper/height.tex) | A height bound for stabilization trees and a [sharp two-state example](paper/tight.tex) |
| [Appendix B](paper/probe.tex) | Persistent memory for a single query with a specified failure budget |
| [Appendix C](paper/certificates.tex) | A fixed cut on two alphabets, quantitative bounds and the finite inputs to the inductions |
| [Appendix D](paper/verification.tex) | Formal proof guide, certificate dependencies and executable checks |

## Three observation costs on one binary table

[Theorem 6.1](paper/states.tex) compares three questions on the same positive two-state table with an arbitrary fixed initial probability. It uses the order of the letters to vary the translation, their counts to vary the slope, and inverse images of a threshold to decide which distinctions a suffix can detect. This argument needs no numerical certificates.

| Requested output | State complexity as the error or gap $y$ tends to zero |
| --- | --- |
| Whole matrix | $\Theta(y^{-1}\log^2(1/y))$ |
| One acceptance probability | $\Theta(y^{-1})$ |
| One threshold, uniformly in its location | $O(y^{-\alpha})$ for some $\alpha<1$ |

[Theorem C.1](paper/certificates.tex) then fixes $x_*=30165/92416$. With only the three complete blocks `BAA`, `ABA` and `AAB` as letters, the cost is $\Theta(y^{-\log_3 2})$. For arbitrary binary inputs, the lower bound is $\Omega(y^{-\log_{81}(1899/100)})$ and the upper bound is $O(y^{-11/13})$. The upper bound is uniform over thresholds. The exact binary growth rate at $x_*$ remains undetermined.

To generate and check a threshold DFA and verify the integer certificates in [Appendix C](paper/certificates.tex), run the following from the repository root with Python 3.10 or later.

```sh
python code/threshold.py -o rounding.json --dfa separator.json
python code/threshold.py --verify rounding.json --dfa separator.json
python code/verify_bounds.py
python code/test_threshold.py
```

The [separator](code/threshold.py) protects the comparisons that short suffixes can make. It works with rational numbers. The [certificate checks](code/verify_bounds.py) verify one-step inequalities that extend to arbitrary lengths by induction. The three-block result uses 35 explicit word identities to start an induction. The sharper binary estimates and the interval result use the separate integer vectors in [Appendix D](paper/verification.tex).

## Run the matrix example

From the repository root, using Python 3.10 or later with the standard library only, run

```sh
python code/construct.py code/example.json -o machine.json
python code/construct.py code/example.json --verify machine.json
python code/test_construct.py
python code/compare_example.py
```

The example has two noncommuting input matrices. The resulting 11-state machine has a maximum absolute row-sum error bound of $3/32$, below the requested $1/8$. The last command compares the bundled JSON data with the constants in [Example.lean](lean/Example.lean). That file proves the matrix and threshold guarantees for **all** words on these two letters.

The [general formalization](lean/Paper.lean) treats real stochastic tables. The [constructor](code/construct.py) uses exact rational arithmetic and a separate search algorithm. The Python implementations have no end-to-end Lean verification. The [Lean guide](lean/README.md) lists the proof entry points and the three finite checks that rely on compiled evaluation.

## Use of generative AI

The author directed the research and used OpenAI Codex throughout the project. Codex helped formulate theorems, develop and scrutinize proofs, search for counterexamples, and locate and compare prior work. It also drafted and revised the manuscript and wrote the Lean formalization, Python implementation and tests. Lean checked the formal proofs. These checks do not establish historical priority or certify the general Python implementation. The author is responsible for the claims, citations and accompanying materials.

## Build the manuscript

Run the following in a shell with Tectonic installed. The bibliography is included in the LaTeX sources.

```sh
cd paper
tectonic main.tex
```

The result is `paper/main.pdf`. The compiled paper is also available at the [repository root](RegularApproximation.pdf).

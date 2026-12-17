# Regular Approximation of Leaktight Probabilistic Automata

**HelinZhao** · Beijing Starixs Technology Co., Ltd. · [ORCID 0009-0009-9979-1722](https://orcid.org/0009-0009-9979-1722)

[Read the paper](RegularApproximation.pdf) · [LaTeX source](paper/main.tex) · [Python implementation](code/README.md) · [Lean proofs](lean/README.md)

Given a finite alphabet of stochastic matrices, how much memory does it take to estimate their product after reading a word of arbitrary length?

**Main result.** At every positive accuracy, a single deterministic finite automaton with matrix outputs can uniformly approximate all word products if and only if the transition table is leaktight. The machine may depend on the accuracy. The error bound holds for every word and every matrix entry at once.

For any initial distribution and accepting set, the forward implication yields a regular language that accepts all words of value at least $x+y$ and rejects all words of value at most $x$, for $y>0$. This answers the leaktight case of the question on [page 14:4 of Chadha, Sistla and Viswanathan, CSL 2018](https://drops.dagstuhl.de/storage/00lipics/lipics-vol119-csl2018/LIPIcs.CSL.2018.14/LIPIcs.CSL.2018.14.pdf#page=4). A single acceptance test can miss a leak, for instance when the accepting set is empty.

## Reading guide

| Location | Result |
| --- | --- |
| [Sections 1–2](paper/intro.tex) | Matrix approximation, threshold separation, examples and the [extended Markov monoid](paper/algebra.tex) |
| [Section 3](paper/approximation.tex) | A finite regular cover with common support-preserving subsequence representatives of polylogarithmic length in the inverse accuracy |
| [Section 4](paper/spectral.tex) | Six equivalent conditions, including a uniform nonperipheral spectral gap, continuity of the factorial-power limit and tests observing only diagonal entries |
| [Section 5](paper/consequences.tex) | Polynomial closure, star-free languages under an aperiodicity assumption, value bounds and profinite extension |
| [Appendix A](paper/height.tex) | A height bound for stabilization trees and a [sharp two-state example](paper/tight.tex) |
| [Appendix B](paper/probe.tex) | Persistent memory for a single query with a specified failure budget |

## Run the example

From the repository root, using Python 3.10 or later with the standard library only, run

```sh
python code/construct.py code/example.json -o machine.json
python code/construct.py code/example.json --verify machine.json
python code/test_construct.py
python code/compare_example.py
```

The example has two noncommuting input matrices. The resulting 11-state machine has a maximum absolute row-sum error bound of $3/32$, below the requested $1/8$. The last command compares the bundled JSON data with the constants in [Example.lean](lean/Example.lean). That file proves the matrix and threshold guarantees for **all** words on these two letters.

The [general formalization](lean/Paper.lean) treats real stochastic tables. The [constructor](code/construct.py) uses exact rational arithmetic and a separate search algorithm. The implementation itself has no end-to-end Lean verification.

## Use of generative AI

The author directed the research and used OpenAI Codex throughout the project. Codex helped formulate theorems, develop and scrutinize proofs, search for counterexamples, and locate and compare prior work. It also drafted and revised the manuscript and wrote the Lean formalization, Python implementation and tests. Lean checked the formal proofs. These checks do not establish historical priority or certify the general Python implementation. The author is responsible for the claims, citations and accompanying materials.

## Build the manuscript

Run the following in a shell with Tectonic installed. The bibliography and all figure definitions are included in the LaTeX sources.

```sh
cd paper
tectonic main.tex
```

The result is `paper/main.pdf`. The compiled paper is also available at the [repository root](RegularApproximation.pdf).

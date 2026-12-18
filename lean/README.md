# Lean proofs

The five Lean files import specific Mathlib modules and can be checked separately. [Threshold.lean](Threshold.lean) also reads three [integer vectors](data) distributed with the source.

## Check the proofs

The files were checked with **Lean 4.36 WebAssembly and Mathlib 4.36**, strict elaboration and warnings treated as errors. The repository includes neither a Lean runtime nor the Mathlib cache.

With a compatible Lean and Mathlib environment already on the search path, run the following from the repository root. For example, inside an existing Mathlib project, run `lake env python /path/to/lean/check.py` with the path to this repository's script.

```sh
python lean/check.py
python lean/check.py --only BinaryAccuracy --only Threshold --only PressureBarrier
```

For a compatible Node-based WASM driver that supports `--strict` and `-D warningAsError=true`, use

```sh
python lean/check.py --driver /path/to/check.mjs
```

[check.py](check.py) invokes the chosen checker on all five files and inspects the diagnostics, signatures and axiom reports. Its only Python dependency is the standard library. The WebAssembly route was used for the checks reported here. Native Lean and a separate kernel have not been tested for this distribution.

| File | Project axiom reports | Controls | Signature checks |
| --- | ---: | ---: | ---: |
| [Paper.lean](Paper.lean) | 241 | 4 | 43 |
| [Example.lean](Example.lean) | 5 | 4 | 2 |
| [BinaryAccuracy.lean](BinaryAccuracy.lean) | 7 | 4 | 3 |
| [PressureBarrier.lean](PressureBarrier.lean) | 2 | 4 | 2 |
| [Threshold.lean](Threshold.lean) | 21 | 4 | 5 |
| Total | 276 | 20 | 55 |

The controls have known dependencies. Each project report must use only a subset of `propext`, `Classical.choice` and `Quot.sound` plus any specific compiled decision dependencies listed [below](#certificate-dependencies). Use the first command for the full audit or the second to select the three quantitative files. The same selection works with `--driver`.

## Where to start

The principal theorem [`LT.Paper.criterion`](Paper.lean#L17152) bundles five equivalences with the same leaktightness condition. [`LT.Paper.separation`](Paper.lean#L17168) applies the result to a single initial state and a chosen accepting set. The formalization uses entrywise error. In dimension $d$, entrywise accuracy $\varepsilon/(2d)$ gives a maximum absolute row-sum bound of at most $\varepsilon/2$.

| Paper | Declaration |
| --- | --- |
| Definition 1.1 and the discussion after Lemma 4.1 | [`LT.LeakBridge.MatrixLeak`](Paper.lean#L17027) and [`LT.LeakBridge.matrixLeaktight_iff`](Paper.lean#L17129) |
| Corollary 1.3 for mixed starts | [`LT.Value.mixedRegular`](Paper.lean#L8023) |
| Theorem 2.2 and Lemma 2.4 | [`FT.FGKO.theorem314`](Paper.lean#L15923) and [`LT.Input.fgko315`](Paper.lean#L16386) |
| Theorem 3.2 and Corollary 3.3 | [`LT.ShortWitness.explicitCover`](Paper.lean#L16403) and [`LT.Input.explicitSubsequence`](Paper.lean#L16441) |
| Lemma 4.2 and Proposition 4.3 | [`LT.Paths.traceJump`](Paper.lean#L12485) and [`LT.Paths.diagonalWindow`](Paper.lean#L11980) |
| Theorem 4.4 | [`LT.Paper.criterion`](Paper.lean#L17152) |
| Corollary 5.2 | [`LT.Quant.profinite`](Paper.lean#L11682) |
| Appendix A | [`LT.SwapHeight.minimum`](Paper.lean#L16635) and [`LT.SwapHeight.shortest`](Paper.lean#L16674) |
| Appendix B | [`LT.Quant.measureLeastCost`](Paper.lean#L13456) and [`LT.Quant.measureExactLower`](Paper.lean#L13471) |

The leak bridge relates numerical idempotence of a limit matrix to idempotence of its support at the level of existence of a leak. These conditions can differ for a particular matrix. The formal proofs sometimes use a different argument from the manuscript.

## Observation costs

[Section 6](../paper/states.tex) proves the strict differences in cost analytically. [Theorem C.1](../paper/certificates.tex) gives the fixed-cut results. [Appendix D](../paper/verification.tex) maps the paper to the proof and data files.

The state bounds are expressed by upper and lower estimates with explicit quantifiers over machines, accuracies and words. A two-state product is represented by its action at initial probabilities 0 and 1. The matrix estimate uses the sum of the two absolute errors in each row. The threshold predicate allows either answer on the open gap.

| Statement | Entry points |
| --- | --- |
| Matrix and scalar bounds, one-letter comparison | [BinaryAccuracy.lean](BinaryAccuracy.lean) · `Accuracy.matrix_theta`, `Accuracy.scalar_theta`, `Accuracy.Unary.logarithmic`, `Accuracy.Unary.finite_cases` |
| Protected cuts and general upper bounds | [Threshold.lean](Threshold.lean) · `Separation.System.quantize`, `Separation.System.pressure`, `Separation.System.lattice` |
| Three complete blocks, 81 complete blocks, binary letters | [Threshold.lean](Threshold.lean) · `Separation.three_theta`, `Separation.block_bounds`, `Separation.binary_bounds` |
| Variation with the threshold | [Threshold.lean](Threshold.lean) · `Separation.dense_bounds`, `Separation.Ends.endpoints` |
| Finite-depth obstruction and existence of the pressure exponent | [PressureBarrier.lean](PressureBarrier.lean) · `PressureBarrier.barrier`, `PressureBarrier.unique_pressure` |

### Certificate dependencies

The matrix and scalar bounds, the general sublinear threshold upper bound and the matching three-block result use only the standard Lean axioms. Three finite checks in [Threshold.lean](Threshold.lean) use `native_decide`, which adds trust in compiled evaluation. Each row names the declaration that introduces the dependency. The checker requires the precise set of these dependencies on every audited consequence.

| Declaration in `Separation` | Input | Role |
| --- | --- | --- |
| `Three.gridCheck` | [interval.txt](data/interval.txt) | Lower bound over an interval of thresholds |
| `Eleven.certificate` | [blocks.txt](data/blocks.txt) | Stronger lower bound at the fixed threshold |
| `BinaryUpper.certificate` | [binary.txt](data/binary.txt) | Uniform binary upper exponent $11/13$ |

The data files contain one nonnegative decimal integer per line. Keep them next to the proof in the `data` directory. For the WASM driver, the checker copies the source and data into a temporary directory and redirects the three `include_str` paths to the driver's `/orig` mount. The native command uses the original relative paths.

Run `python code/verify_bounds.py` for an independent exact-arithmetic implementation of the numerical checks, including the 35 inverse paths and 81 affine block maps. The Python check and the Lean proofs share witness data.

## Worked example

[`LT.Example.errBound`](Example.lean#L64) proves the row error bound for every word. [`LT.Example.cut`](Example.lean#L78) handles the two endpoint decisions. The letters `false` and `true` denote `a` and `b`, respectively. [compare_example.py](../code/compare_example.py) checks the two input matrices, the 22 transitions, the 11 outputs and acceptance flags, the error bounds and the representative words against the [bundled machine](../code/example.dfa.json). The finite comparison is a separate Python check.

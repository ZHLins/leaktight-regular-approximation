# Lean proofs

[Paper.lean](Paper.lean) and [Example.lean](Example.lean) are independent files. Both import specific Mathlib modules. Neither requires a generated source file or imports the other.

## Check the proofs

The files were checked with **Lean 4.36 WebAssembly and Mathlib 4.36**, strict elaboration and warnings treated as errors. The repository includes neither a Lean runtime nor the Mathlib cache.

With a compatible Lean and Mathlib environment already on the search path, run the following from the repository root. For example, inside an existing Mathlib project, run `lake env python /path/to/lean/check.py` with the path to this repository's script.

```sh
python lean/check.py
```

For a compatible Node-based WASM driver that supports `--strict` and `-D warningAsError=true`, use

```sh
python lean/check.py --driver /path/to/check.mjs
```

[check.py](check.py) invokes the chosen checker on both files and inspects the diagnostics, signatures and axiom reports. Its only Python dependency is the standard library. The WebAssembly route was used for the checks reported here. Native Lean and a separate kernel have not been tested for this distribution.

| File | Project axiom reports | Controls | Signature checks |
| --- | ---: | ---: | ---: |
| [Paper.lean](Paper.lean) | 241 | 4 | 43 |
| [Example.lean](Example.lean) | 5 | 4 | 2 |

The controls have known dependencies. The project reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. For the full statements and reports, run the Lean checker directly on either source file.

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

## Worked example

[`LT.Example.errBound`](Example.lean#L64) proves the row error bound for every word. [`LT.Example.cut`](Example.lean#L78) handles the two endpoint decisions. The letters `false` and `true` denote `a` and `b`, respectively. [compare_example.py](../code/compare_example.py) checks the two input matrices, the 22 transitions, the 11 outputs and acceptance flags, the error bounds and the representative words against the [bundled machine](../code/example.dfa.json). The finite comparison is a separate Python check.

# Constructing and verifying a finite machine

[construct.py](construct.py) takes rational row-stochastic matrices and a positive rational tolerance. It returns a deterministic finite machine with a matrix attached to each state, a leak witness, or an inconclusive result when a search limit is reached. A threshold query adds a Boolean acceptance flag to each output.

## Examples

Run these commands from the repository root with Python 3.10 or later. All dependencies are in the standard library.

```sh
python code/construct.py code/example.json -o machine.json
python code/construct.py code/example.json --verify machine.json
python code/construct.py code/example.json --patterns-only -o patterns.json
python code/construct.py code/example.json --verify patterns.json
```

On [example.json](example.json), the default search returns the [11-state machine](example.dfa.json) with a certified error bound of $3/32$. Pattern search alone gives 31 states with bound $1/128$. Neither search optimizes the state count.

[leak.json](leak.json) gives the three-state table of Example 1.4. The following command reports the missing edge in a pair of idempotent relations and exits with status 1.

```sh
python code/construct.py code/leak.json
```

A detected leak rules out uniform matrix approximation at every accuracy taken together. A particular tolerance or acceptance test may still permit approximation.

## Data format

- `dimension` is a positive integer. `letters` maps distinct names to square matrices of that size. Each row sums to one. Use integers or quoted rational numbers such as `"3/7"`. Floating-point JSON values are rejected.
- `epsilon` is positive. For every word, the maximum absolute row sum of the error is at most the final state's `bound`, which is strictly less than `epsilon`.
- The optional `cut` specifies `initial`, `final`, `x` and `y`. This program requires $x\ge 0$ and $y\ge 2\varepsilon$. It rejects probabilities at or below $x$ and accepts probabilities at or above $x+y$.
- All indices start at zero. Look up the input letter in `symbols` and use its index `a` to advance from `s` to `transition[s][a]`, beginning at `start`. Each entry of `output` contains a word of symbol indices, its matrix, the error bound and optionally `accept`.

| Exit | Meaning |
| ---: | --- |
| 0 | Machine constructed or supplied certificate verified |
| 1 | Leak witness found during synthesis |
| 2 | Input, verification or file error |
| 3 | Search limit reached |

For bounded experiments use, for example, `--max-length 4 --max-states 1000`. These settings cap the search depth and states in one determinization. The support closure, intermediate grammar size, integer sizes and runtime can still be large. The default search has no resource bound.

## How the certificates work

The program closes the support pairs under multiplication and stabilization and tests the [FGKO leak-witness condition](https://lmcs.episciences.org/1572/pdf#page=17). It also stores a shortest word realizing each reachable ordinary support.

Write $U,V$ for the two end products, $e$ for the support of an unknown middle matrix $M$, and $C$ for the chosen approximation to $MV$. Define

$$
D(U,V,e,C)=\max_i\sum_j U_{ij}\max_{k\in e(j)}\|V_{k,*}-C_{j,*}\|_1 .
$$

Row $j$ of $MV$ is a convex combination of the indicated rows of $V$. Thus $D$ bounds the maximum absolute row sum of $UMV-UC$. If the end products are also approximated, their errors add by the triangle inequality and stochasticity.

**Fixed ends.** At level $n$ the search tries every prefix and suffix length totaling $n$. Shorter words are stored exactly. For other words it retains both ends and the middle support, replacing the middle with its shortest support representative $r_e$. Here $C=P_{r_e}V$. Failure of this test leads to the pattern search.

**Patterns.** For each representative of length at most $n$, consider every recursive binary split into nonempty subwords $u,v$. Between them allow precisely those gap words $z$ satisfying

$$
D(P_u,P_v,s(z),P_v)<\varepsilon/(n+1).
$$

The same rule applies at the outer ends, using an empty word on the missing side. Each gap language is a union of support fibers. A nonempty representative of length $m$ has $m-1$ internal gaps and two outer gaps, so the error is strictly below $(m+1)\varepsilon/(n+1)$. The empty representative covers the identity-support fiber exactly. The implementation determinizes the joint recognizer and checks that every reachable state has a valid output. Retaining the entire subset of recognizer states allows overlaps.

**Termination.** For a fixed leaktight table the bounded-height trees of [Sections 2 and 3](../paper/approximation.tex) have common height bound $H$. At each wide node keep the first and last $K$ children when there are at least $2K$ children. This preserves the label and gives representatives of length at most $n=(2K)^H$. An omitted middle has support $E$ or the identity. The prefix puts at most $\rho^K$ mass on transient states. Within each closed class, any two rows of the suffix differ by at most $2\rho^K$ in row distance. Hence the gap penalty above is at most $4\rho^K$, where $0<\rho<1$ is independent of $K$. For large enough $K$ it is below $\varepsilon/(n+1)$. Ordinary joins can use empty gaps. Empty representatives of identity support may be absorbed in adjacent gaps without changing their supports. Some search level therefore covers all words.

**Representatives.** An output word can lead to a different state from the one it labels. To obtain a representative reaching each state as in Theorem 1.2, first synthesize at half the requested tolerance, then choose one reaching word per state by breadth-first search. The triangle inequality doubles the old bound. The program verifies the original labels. Changing them requires recomputing the outputs and cuts.

## Tests and proof scope

```sh
python code/test_construct.py
python code/compare_example.py
```

The verifier reconstructs the selected certificate and traverses all reachable pairs of certificate and machine states. It allows state renumbering. Synthesis and verification share code. The [tests](test_construct.py) separately multiply matrices along finite words, exercise both threshold boundaries, check leaking and budget-limited cases, and reject altered certificates. The [Lean example](../lean/Example.lean) proves the guarantees for the concrete 11-state table. The general Python implementation has not been formally verified.

## A single threshold on the binary table

[threshold.py](threshold.py) implements Lemma 6.3 for the table of Theorem 6.1. The probability updates are $A(p)=(64p+3)/76$ and $B(p)=(1444p+69)/1536$. This table is separate from the small matrix example above.

```sh
python code/threshold.py --x 30165/92416 --gap 1/32 --initial 0 -o rounding.json --dfa separator.json
python code/threshold.py --verify rounding.json --dfa separator.json
python code/test_threshold.py
```

These are the default parameters. For other rational inputs, supply the same `--x`, `--gap` and `--initial` when verifying. The initial probability must be in $[0,1]$ and the gap must be positive. A run must reject at or below $x$ and accept at or above $x+y$ for gap $y$. Either answer is allowed between these endpoints.

* `rounding.json` records the initial probability, threshold and gap, a rational score at each reachable state and the corresponding transitions and decisions.
* `separator.json` contains only the DFA. Start at `start`. On letter `A` or `B`, follow column 0 or 1 of `next`. At the end, read the Boolean in `accept` at the current state. All indices start at zero.

For the defaults the constructor finds 422 reachable scores. Partition refinement gives 395 states for the language chosen by this construction. Another choice of decisions inside the gap could use fewer states.

The constructor rounds down using a uniform grid augmented with inverse images of the midpoint. For $0<y\le1$ it rounds the slope cutoff $y^{2/13}$ upwards within a factor of $9/8$ using rational comparisons. It stops an inverse branch outside the probability interval or at the cutoff. Small gaps can still require many states.

The verifier checks the initial projection and every transition for downward rounding, a bounded deficit and preservation of every protected comparison. Lemma 6.3 extends those local conditions to arbitrary words. The verifier also traverses the reachable product with the exported DFA to check that both machines make identical decisions. The verifier and constructor share the cut computation.

### Checking the quantitative bounds

```sh
python code/verify_bounds.py
```

[verify_bounds.py](verify_bounds.py) reads the explicit paths and block words from [Threshold.lean](../lean/Threshold.lean) and the three integer vectors from [lean/data](../lean/data). It checks the affine identities, residues, coverage, positive entries at the specified cuts, and upper and lower inequalities of [Appendix C](../paper/certificates.tex). [Appendix D](../paper/verification.tex) identifies the files behind each bound. The verification uses exact arithmetic and requires no search for witnesses or Lean installation. The induction over all word lengths is proved in the paper and in Lean. The Python programs themselves have no end-to-end formal verification.

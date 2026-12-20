# Other-01 in Lean 4: the slowest-chain conjecture and the exact Miura-ori diameter

This repository is a Lean 4 check of the main results of

> Simon Watts, *The slowest-chain conjecture and the exact diameter of rectangular Miura-ori flip graphs*, Zenodo preprint (2026), [doi:10.5281/zenodo.22019186](https://doi.org/10.5281/zenodo.22019186).

The problem was posed by Gupta ([arXiv 2606.22614](https://arxiv.org/abs/2606.22614)). It is Other-01 on [simonrj.github.io](https://simonrj.github.io/#other-01).

The proof uses Lean 4.19.0 and Mathlib v4.19.0. It contains no `sorry`, no `admit` and no new axioms. Every main theorem depends only on Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

Everything below is proved in Lean, with no assumed inputs, about Gupta's height-function model of the flip graph.

**The model (defined in `Other01/FlipGraph.lean`).** The grid is the m × n grid graph, `pathGraph m □ pathGraph n`. A vertex of the flip graph is a height function: an integer function on the grid that changes by exactly 1 along every grid edge and is 0 at the corner (0, 0). Two height functions are joined when one comes from the other by a flip: raise a strict local minimum by 2, or lower a strict local maximum by 2, and then shift the whole function so the corner is 0 again.

| Paper | Lean name | What it says |
| --- | --- | --- |
| Theorem 1.2 | `Miura.diam_flipGraph` | For m, n ≥ 2, the diameter of the flip graph is (r/12)(3s² + r² − 4 + 3ε), with r = min(m, n), s = max(m, n), and ε = 1 when m + n is odd, 0 otherwise. |
| Theorem 5.2 | `Miura.diam_flipGraph_eq_Dmn` | The diameter equals D(m, n), the dispersion of the antidiagonal function (i, j) ↦ i + j. |
| | `Miura.flipGraph_connected` | The flip graph is connected. |
| Theorem 1.1 | `Miura.slowest_chain` | The slowest-chain conjecture: for m ≥ n ≥ 1, every ν-chain has total weight at most D(m, n). Here ν(s) is the least closed-neighbourhood size of an order ideal of size s, a ν-chain is 1 ≤ c₀ < c₁ < … ≤ mn − 1 with c_{j+1} ≥ ν(c_j), and the weight of c is min(c, mn − c). |
| Theorem 1.1, sharpness | `Miura.slowest_chain_sharp` | The antidiagonal chain is a ν-chain whose weight is exactly D(m, n). |
| Corollary 5.1 | `Miura.disp_le_Dmn` | Every 1-Lipschitz function on the grid has dispersion at most D(m, n). |
| Proposition 5.3 | `Miura.Dmn_closed_form` | 12·D(m, n) = n(3m² + n² − 4 + 3ε) for m ≥ n ≥ 1. |
| Gupta's distance formula | `Miura.edist_flipGraph` | The flip distance between f and g is the dispersion of (f − g)/2. |
| Isoperimetric bound | `Miura.iso` | For every set A of grid cells with 0 < \|A\| < mn, \|N[A]\| ≥ \|A\| + J(\|A\|). |

Two steps that the paper takes from Gupta are proved here from scratch: the distance formula, and the isoperimetric bound. The bound is proved for every set of cells by column and row compression, so Gupta's reduction to monotone sets (his Proposition 4.4) is not needed.

## What is not formalised

The link between real Miura-ori crease patterns and height functions is not in Lean. That link is Gupta's translation, building on Ginepro and Hull, of flat-foldable Miura-ori patterns into height functions. The Lean theorems are about the height-function graph, which is the graph the paper works with from Section 2 onward.

## Files

| File | Contents |
| --- | --- |
| `lean/Other01/Dispersion.lean` | Dispersion, level sets and the level-crossing identity |
| `lean/Other01/FlipGraph.lean` | Grid, height functions, flips, parity and the distance formula |
| `lean/Other01/Ranks.lean` | Rank layers of the grid and the size J(s) of the next rank step |
| `lean/Other01/Weights.lean` | Prefix weights Λ and the step price (Proposition 4.2) |
| `lean/Other01/ShadowBound.lean` | The shadow bound for column-height profiles (Lemma 3.2) |
| `lean/Other01/Compression.lean` | Column and row compression and the isoperimetric bound |
| `lean/Other01/Chain.lean` | The antidiagonal, D(m, n) and Corollary 5.1 |
| `lean/Other01/ClosedForm.lean` | The closed form of D(m, n) (Proposition 5.3) |
| `lean/Other01/Main.lean` | Theorems 5.2 and 1.2 |
| `lean/Other01/SlowestChain.lean` | Theorem 1.1 and its sharpness |
| `lean/CheckAll.lean` | Prints each main statement and its axioms |
| `lean/axioms.txt` | Output of `CheckAll.lean` from a clean build |
| `SHA256SUMS` | Checksums of the Lean sources and `axioms.txt` |

## How to check it

You need [elan](https://github.com/leanprover/elan). From a fresh clone:

```
cd lean
lake exe cache get
lake build
lake env lean CheckAll.lean
```

`lake build` should end with `Build completed successfully.` The last command prints every main theorem with the line `depends on axioms: [propext, Classical.choice, Quot.sound]`, matching `lean/axioms.txt`. To check that no proof is skipped, run `grep -rnE "sorry|admit|^axiom" lean/Other01` and expect no output.

## Provenance

The Lean code was written with AI assistance for Simon Watts in December 2026 and checked by the Lean kernel. The kernel check is the guarantee, not the author.

## Licence

The code is under the MIT licence (see `LICENSE`). The paper is on Zenodo under its own licence.

# A sharp order barrier for convex mixtures of positive splittings

Author: Dmitry Serikov (dmitry.serikoff@gmail.com) · Repository: https://github.com/dimaq12/chernoff-positivity-lindblad-lean

Lean 4 formalisation accompanying the paper
[*A sharp order barrier for convex mixtures of positive splittings, with a qubit Lindblad example*](paper/positivity_mixture_barrier_lindblad.pdf) ([Russian edition](paper/positivity_mixture_barrier_lindblad_ru.pdf)).

A composition $S(\tau) = e^{a_0\tau A}e^{b_0\tau B} \cdots e^{a_{m-1}\tau A}e^{b_{m-1}\tau B}$ with
$\sum_i a_i = \sum_i b_i = 1$ and all $b_i \ge 0$ cannot approximate $e^{\tau(A+B)}$ to order three
(Sheng, Suzuki, Goldman–Kaper, Blanes–Casas). For convex mixtures
$\sum_r w_r S_r(\tau)$ with all coefficients and weights positive the barrier is also due to Sheng (1989);
here the $a_i$ are arbitrary real numbers and the bound is quantitative and sharp. The cubic functional $\Delta$ of Blanes and Casas is affine in the word coefficients
of a composition, so it can be averaged over a mixture. If every composition in the mixture is
normalised, has at most $k$ slots with $b_i > 0$ and arbitrary real $a_i$, then the averaged defect is
at least $1/(12k^2)$, with equality exactly when every component of positive weight is, after merging
consecutive $A$-factors, the $k$-fold Strang composition. For completely positive product formulas
for a driven, damped qubit (unitary steps of either sign, dissipative steps forward in time) the
averaged residuals are detected by an explicit state and functional.

## Main results

| Result | Lean declaration |
|---|---|
| decomposition of $\Delta - 1/(12k^2)$ into nonnegative terms | `ChernoffProductNotes.PositivityMixtureSharp.thirdDefect_sub_inv_eq` |
| $\Delta \ge 1/(12k^2)$, $k$ active slots | `ChernoffProductNotes.PositivityMixtureSharp.thirdDefect_ge_inv_activeCount` |
| equality iff $k$-fold Strang composition | `ChernoffProductNotes.PositivityMixtureSharp.thirdDefect_eq_iff_kFoldStrang` |
| $\Delta = 1/(12k^2)$ for the $k$-fold Strang composition | `ChernoffProductNotes.PositivityMixtureSharp.kFoldStrang_thirdDefect` |
| $\Delta$ of a mixture in terms of averaged word residuals | `ChernoffProductNotes.PositivityMixtureSharp.mixture_thirdDefect_eq_residuals` |
| convex mixtures: averaged defect $\ge 1/(12k^2)$ | `ChernoffProductNotes.PositivityMixtureSharp.convex_mixture_sharp_k_step_barrier` |
| convex mixtures: equality case | `ChernoffProductNotes.PositivityMixtureSharp.convex_mixture_eq_iff` |
| qubit: residual identity | `ChernoffProductNotes.PositivityMixtureSharp.qubit_word_residual_identity` |
| qubit: $\lvert g(R_3u_0)\rvert + 2\lvert g(R_2u_0)\rvert \ge 5/(72k^2)$ | `ChernoffProductNotes.PositivityMixtureSharp.qubit_gksl_mixture_word_residual_lower_bound` |
| staircase identity for $\Delta$ | `ChernoffProductNotes.ChernoffPositivityBarrier.thirdDefect_eq_sum_stairIntegral` |
| weaker bound $1/(12m^2)$ in the number $m$ of slots | `ChernoffProductNotes.ChernoffPositivityBarrier.thirdDefect_ge_inv` |
| illustration: Chin's fourth-order commutator-corrected splitting | `ChernoffProductNotes.CarnotChin.chin_positive_fourth_order_splitting` |
| illustration: Kraus completeness identity $\sum K^*K = 1$ for a rational Lindblad Kraus map | `ChernoffProductNotes.LindbladCayley.lindblad_kraus_completeness` |

Declarations are given by their full names; the appendix of the paper maps every formalised
statement to its declaration. The algebraic part of the results is formalised: the cubic identity,
the sharp bound, the equality case, the mixture theorem, the qubit coefficient identity, the second
qubit identity (`qubit_word_residual_identity_l0`) and the linear independence of $\hat H^2$,
$\hat D^2$, $\hat H\hat D$, $\hat D\hat H$ (`Hq_Dq_products_linearIndependent`). Proved in the paper
only: the identification of the word sums with the Taylor coefficients of products of exponentials,
the remainder estimates and the resulting trace-norm lower bounds $\tau^3/(54k^2)$ for the qubit (for
$0<\tau\le1/(20k^2\Lambda^4)$, $\Lambda$ depending on the Hamiltonian time of the components with
positive weight) and $\tau^3/(36k^2)$ (for $0<\tau\le c/k^2$, uniform in the Hamiltonian steps, via
the interaction picture), the general nondegeneracy statement, and the extension to infinite
mixtures.

## Building

The library uses Lean `leanprover/lean4:v4.36.0` and Mathlib (`v4.36.0`, pinned in `lake-manifest.json`).

```
lake exe cache get && lake build
```

The axiom audit prints the axioms of every public theorem and definition of the library:

```
lake env lean AxiomAudit.lean
```

All 281 entries depend at most on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no use of `native_decide` (`Lean.ofReduceBool`).

## Contents

| Path | Description |
|---|---|
| `ChernoffProductNotes/` | Lean 4 library, 4 modules (namespace `ChernoffProductNotes`) |
| `ChernoffProductNotes.lean` | root file importing all modules |
| `AxiomAudit.lean` | `#print axioms` for every public declaration |
| `paper/positivity_mixture_barrier_lindblad.tex`, `.pdf` (`_ru.tex`, `_ru.pdf`) | the paper, English and Russian editions (with `positivity_refs.bib`) |

The modules are the minimal set closed under `import` containing the modules cited in the
paper.

## License

Apache License 2.0, see `LICENSE`.

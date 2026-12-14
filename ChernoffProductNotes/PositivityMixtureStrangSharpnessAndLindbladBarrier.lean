import ChernoffProductNotes.ChernoffPositivityOrderBarrier

/-!
# Sharp constant in the positivity order barrier, the equality case, and a qubit GKSL witness

This module sharpens `ChernoffProductNotes.ChernoffPositivityOrderBarrier`. We keep its slot
convention: `m` pairs `(aᵢ, bᵢ)` encode `e^{a₀τA} e^{b₀τB} ⋯ e^{a_{m-1}τA} e^{b_{m-1}τB}`, with
`cᵢ = a₀ + ⋯ + aᵢ` (`cPart`) and `Yᵢ = b₀ + ⋯ + b_{i-1}` (`yPart`). A trailing `A`-step is encoded
by a final slot with `b = 0`.

## 1. Blanes–Casas cubic sums and the sharp constant

With `βᵢ = cᵢ − Yᵢ` and `γᵢ = Yᵢ₊₁ − cᵢ` one has `βᵢ + γᵢ = bᵢ` and
`stairIntegral a b i = (βᵢ³ + γᵢ³)/3 = bᵢ³/12 + bᵢ (βᵢ − γᵢ)²/4`; summed over the slots this is,
up to the factor `1/3`, the cubic functional `w₃` of Blanes and Casas. If `k` is the number of
slots with `bᵢ > 0` (`activeCount`), then `thirdDefect ≥ 1/(12 k²)`
(`thirdDefect_ge_inv_activeCount`), with equality exactly when every active step has length `1/k`
and its `A`-time `cᵢ` sits at the midpoint `(2j + 1)/(2k)` of the `j`-th active step
(`thirdDefect_eq_iff_kFoldStrang`); the `k`-fold Strang composition attains it
(`kFoldStrang_thirdDefect`). The bound passes to convex mixtures, with the same equality case
(`convex_mixture_sharp_k_step_barrier`, `convex_mixture_eq_iff`).

## 2. Third-order word residual of a mixture

For an arbitrary real algebra, `secondWordSum` and `thirdWordSum` are the degree-two and
degree-three parts of the word expansion of a composition (with the word coefficients written out
slot by slot). Their residuals against `(A + B)²/2` and `(A + B)³/6` are expressed through the
three numbers `c(AB) − 1/2`, `c(AAB) − 1/6`, `c(ABB) − 1/6` (`secondWordSum_sub`,
`thirdWordSum_sub`), and the combination entering `thirdDefect` is affine in them.

## 3. A qubit GKSL witness

For the qubit generator `ℒ = ℋ + 𝒟` with Rabi drive `ℋρ = −(i/4)[σₓ, ρ]` and amplitude damping
`𝒟ρ = 4(σ₋ρσ₊ − ½{σ₊σ₋, ρ})` in Bloch coordinates (`bloch_rabi`, `bloch_decay`) and the pure state
`ρ₀` with Bloch coordinates `uₖ = tr(σₖρ₀)/2 = (1/2, 1/3, 1/3, 1/6)` (`v0`), the linear functional `g(u) = −u_y + 2u_z` satisfies
`g(R₃) + 2 g(R₂) = (5/6) · ⟨thirdDefect⟩` for the averaged word residuals `R₂, R₃` of every convex
mixture of compositions of `e^{aτℋ}` (`a` real) and `e^{bτ𝒟}` (`b ≥ 0`); hence
`|g(R₃)| + 2|g(R₂)| ≥ 5/(72 k²)` (`qubit_gksl_mixture_word_residual_lower_bound`). The identification
of the word sums with Taylor coefficients of the product of exponentials, and the resulting
`τ³` lower bounds for small `τ`, are not formalized here. A second functional pair
`ℓ₀(u) = −2u_y + 7u_z`, `p(u) = (3/4)u_y + (3/8)u_z` satisfies `ℓ₀(R₂) = 0` and
`ℓ₀(R₃) + p(R₂)/4 = (8/3) · thirdDefect` (`qubit_word_residual_identity_l0`); it is the algebraic
input of the lower bound that is uniform in the Hamiltonian steps. The products `Ĥ², D̂², ĤD̂, D̂Ĥ`
are linearly independent (`Hq_Dq_products_linearIndependent`), and `ρ₀` is Hermitian
(`rho0_isHermitian`).
-/

open Finset BigOperators
open ChernoffProductNotes.ChernoffPositivityBarrier

namespace ChernoffProductNotes.PositivityMixtureSharp

/-! ## 1. Cubic sums, the sharp constant and the equality case -/

/-- Left half-step `βᵢ = cᵢ − Yᵢ` of the staircase at slot `i`. -/
noncomputable def leftHalf (a b : ℕ → ℝ) (i : ℕ) : ℝ := cPart a i - yPart b i

/-- Right half-step `γᵢ = Yᵢ₊₁ − cᵢ` of the staircase at slot `i`. -/
noncomputable def rightHalf (a b : ℕ → ℝ) (i : ℕ) : ℝ := yPart b (i + 1) - cPart a i

theorem leftHalf_add_rightHalf (a b : ℕ → ℝ) (i : ℕ) :
    leftHalf a b i + rightHalf a b i = b i := by
  simp only [leftHalf, rightHalf, yPart_succ]; ring

/-- The staircase integral is the Blanes–Casas cubic sum `(βᵢ³ + γᵢ³)/3`. -/
theorem stairIntegral_eq_cube_sum (a b : ℕ → ℝ) (i : ℕ) :
    stairIntegral a b i = (leftHalf a b i ^ 3 + rightHalf a b i ^ 3) / 3 := by
  simp only [stairIntegral, leftHalf, rightHalf]; ring

/-- `(β³ + γ³)/3 = (β + γ)³/12 + (β + γ)(β − γ)²/4`. -/
theorem cube_sum_div_three (β γ : ℝ) :
    (β ^ 3 + γ ^ 3) / 3 = (β + γ) ^ 3 / 12 + (β + γ) * (β - γ) ^ 2 / 4 := by ring

theorem stairIntegral_eq_cube_add_sq (a b : ℕ → ℝ) (i : ℕ) :
    stairIntegral a b i = b i ^ 3 / 12 + b i * (leftHalf a b i - rightHalf a b i) ^ 2 / 4 := by
  rw [stairIntegral_eq_cube_sum, cube_sum_div_three, leftHalf_add_rightHalf]

/-- Number of active slots (`bᵢ > 0`) among the first `n`. -/
noncomputable def activeCount (n : ℕ) (b : ℕ → ℝ) : ℕ :=
  ((range n).filter (fun i => 0 < b i)).card

theorem activeCount_succ (n : ℕ) (b : ℕ → ℝ) :
    activeCount (n + 1) b = activeCount n b + if 0 < b n then 1 else 0 := by
  unfold activeCount
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem]; simp
  · simp

/-- Exact power-mean identity: if `∑_{i∈s} bᵢ = 1` and `k = #s > 0`, then
`∑ bᵢ³ − 1/k² = ∑ (bᵢ − 1/k)² (bᵢ + 2/k)`. -/
theorem sum_cube_sub_inv_sq (s : Finset ℕ) (b : ℕ → ℝ) (hs : s.card ≠ 0)
    (hb1 : ∑ i ∈ s, b i = 1) :
    ∑ i ∈ s, b i ^ 3 - 1 / (s.card : ℝ) ^ 2
      = ∑ i ∈ s, (b i - 1 / s.card) ^ 2 * (b i + 2 / s.card) := by
  have hk : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
  have h : ∀ i ∈ s, (b i - 1 / s.card) ^ 2 * (b i + 2 / s.card)
      = b i ^ 3 - 3 / (s.card : ℝ) ^ 2 * b i + 2 / (s.card : ℝ) ^ 3 := by
    intro i _; field_simp; ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hb1, Finset.sum_const, nsmul_eq_mul]
  field_simp; ring

theorem sum_range_eq_sum_active (m : ℕ) (b : ℕ → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0)
    (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ (range m).filter (fun i => 0 < b i), f (b i) = ∑ i ∈ range m, f (b i) := by
  refine Finset.sum_filter_of_ne fun i _ h => ?_
  rcases (hb i).lt_or_eq with h' | h'
  · exact h'
  · exact absurd (by rw [← h', hf]) h

theorem activeCount_ne_zero (m : ℕ) (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hb1 : ∑ i ∈ range m, b i = 1) : activeCount m b ≠ 0 := by
  intro h
  have h0 : (range m).filter (fun i => 0 < b i) = ∅ := Finset.card_eq_zero.mp h
  have := sum_range_eq_sum_active m b id rfl hb
  simp only [h0, Finset.sum_empty, id] at this
  linarith

/-- **Defect decomposition.** With `k = activeCount m b`,
`thirdDefect − 1/(12k²) = ∑ bᵢ(βᵢ − γᵢ)²/4 + (∑_{bᵢ>0} (bᵢ − 1/k)² (bᵢ + 2/k))/12`. -/
theorem thirdDefect_sub_inv_eq (m : ℕ) (a b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (ha1 : ∑ i ∈ range m, a i = 1) (hb1 : ∑ i ∈ range m, b i = 1) :
    thirdDefect m a b - 1 / (12 * (activeCount m b : ℝ) ^ 2)
      = ∑ i ∈ range m, b i * (leftHalf a b i - rightHalf a b i) ^ 2 / 4
        + (∑ i ∈ (range m).filter (fun i => 0 < b i),
            (b i - 1 / activeCount m b) ^ 2 * (b i + 2 / activeCount m b)) / 12 := by
  have hk := activeCount_ne_zero m b hb hb1
  have hS : ∑ i ∈ (range m).filter (fun i => 0 < b i), b i = 1 := by
    have h := sum_range_eq_sum_active m b id rfl hb
    simp only [id] at h
    rw [h]; exact hb1
  have hcube := sum_cube_sub_inv_sq _ b hk hS
  have hcube' : ∑ i ∈ (range m).filter (fun i => 0 < b i), b i ^ 3
      = ∑ i ∈ range m, b i ^ 3 :=
    sum_range_eq_sum_active m b (fun x => x ^ 3) (by norm_num) hb
  unfold activeCount at *
  rw [← hcube, hcube', thirdDefect_eq_sum_stairIntegral m a b ha1 hb1]
  simp only [stairIntegral_eq_cube_add_sq, Finset.sum_add_distrib, ← Finset.sum_div]
  ring

/-- **Sharp lower bound.** For forward `B`-steps and `∑ aᵢ = ∑ bᵢ = 1`,
`thirdDefect ≥ 1/(12 k²)` with `k` the number of active slots. -/
theorem thirdDefect_ge_inv_activeCount (m : ℕ) (a b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (ha1 : ∑ i ∈ range m, a i = 1) (hb1 : ∑ i ∈ range m, b i = 1) :
    1 / (12 * (activeCount m b : ℝ) ^ 2) ≤ thirdDefect m a b := by
  have h := thirdDefect_sub_inv_eq m a b hb ha1 hb1
  have hk : (0 : ℝ) < activeCount m b := by
    exact_mod_cast Nat.pos_of_ne_zero (activeCount_ne_zero m b hb hb1)
  have h1 : 0 ≤ ∑ i ∈ range m, b i * (leftHalf a b i - rightHalf a b i) ^ 2 / 4 :=
    Finset.sum_nonneg fun i _ => by have := hb i; positivity
  have h2 : 0 ≤ ∑ i ∈ (range m).filter (fun i => 0 < b i),
      (b i - 1 / activeCount m b) ^ 2 * (b i + 2 / activeCount m b) :=
    Finset.sum_nonneg fun i _ => by have := hb i; positivity
  linarith

/-- The same bound for any `k` at least the number of active slots. -/
theorem thirdDefect_ge_inv_of_activeCount_le (m k : ℕ) (a b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (ha1 : ∑ i ∈ range m, a i = 1) (hb1 : ∑ i ∈ range m, b i = 1)
    (hk : activeCount m b ≤ k) :
    1 / (12 * (k : ℝ) ^ 2) ≤ thirdDefect m a b := by
  have h := thirdDefect_ge_inv_activeCount m a b hb ha1 hb1
  have h0 : (0 : ℝ) < activeCount m b := by
    exact_mod_cast Nat.pos_of_ne_zero (activeCount_ne_zero m b hb hb1)
  have hk' : (activeCount m b : ℝ) ≤ k := by exact_mod_cast hk
  refine le_trans ?_ h
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- **Equality case, local form.** `thirdDefect = 1/(12k²)` iff every active step has length
`1/k` and its `A`-time is at the midpoint of the step (`βᵢ = γᵢ`). -/
theorem thirdDefect_eq_inv_iff (m : ℕ) (a b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (ha1 : ∑ i ∈ range m, a i = 1) (hb1 : ∑ i ∈ range m, b i = 1) :
    thirdDefect m a b = 1 / (12 * (activeCount m b : ℝ) ^ 2) ↔
      ∀ i ∈ range m, 0 < b i →
        b i = 1 / activeCount m b ∧ leftHalf a b i = rightHalf a b i := by
  have h := thirdDefect_sub_inv_eq m a b hb ha1 hb1
  have hk : (0 : ℝ) < activeCount m b := by
    exact_mod_cast Nat.pos_of_ne_zero (activeCount_ne_zero m b hb hb1)
  set k : ℝ := ((activeCount m b : ℕ) : ℝ) with hkdef
  have n1 : ∀ i ∈ range m, 0 ≤ b i * (leftHalf a b i - rightHalf a b i) ^ 2 / 4 :=
    fun i _ => by have := hb i; positivity
  have n2 : ∀ i ∈ (range m).filter (fun i => 0 < b i),
      0 ≤ (b i - 1 / k) ^ 2 * (b i + 2 / k) := fun i _ => by have := hb i; positivity
  constructor
  · intro hE i hi hbi
    have hz : ∑ i ∈ range m, b i * (leftHalf a b i - rightHalf a b i) ^ 2 / 4
        + (∑ i ∈ (range m).filter (fun i => 0 < b i), (b i - 1 / k) ^ 2 * (b i + 2 / k)) / 12
        = 0 := by rw [← h, hE]; ring
    have s1 := Finset.sum_nonneg n1
    have s2 := Finset.sum_nonneg n2
    have z1 : ∑ i ∈ range m, b i * (leftHalf a b i - rightHalf a b i) ^ 2 / 4 = 0 := by
      linarith
    have z2 : ∑ i ∈ (range m).filter (fun i => 0 < b i),
        (b i - 1 / k) ^ 2 * (b i + 2 / k) = 0 := by linarith
    have e1 := (Finset.sum_eq_zero_iff_of_nonneg n1).mp z1 i hi
    have e2 := (Finset.sum_eq_zero_iff_of_nonneg n2).mp z2 i
      (Finset.mem_filter.mpr ⟨hi, hbi⟩)
    constructor
    · have hpos : 0 < b i + 2 / k := by positivity
      have : (b i - 1 / k) ^ 2 = 0 := by
        rcases mul_eq_zero.mp e2 with h' | h'
        · exact h'
        · linarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    · have : (leftHalf a b i - rightHalf a b i) ^ 2 = 0 := by
        have h4 : b i * (leftHalf a b i - rightHalf a b i) ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp h4 with h' | h'
        · linarith
        · exact h'
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
  · intro hc
    have z1 : ∑ i ∈ range m, b i * (leftHalf a b i - rightHalf a b i) ^ 2 / 4 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases (hb i).lt_or_eq with h' | h'
      · rw [(hc i hi h').2]; ring
      · rw [← h']; ring
    have z2 : ∑ i ∈ (range m).filter (fun i => 0 < b i),
        (b i - 1 / k) ^ 2 * (b i + 2 / k) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
      rw [(hc i hi1 hi2).1]; ring
    rw [z1, z2] at h
    linarith

/-- Under the equal-length condition, `Yₙ = (number of active slots before n) · c`. -/
theorem yPart_eq_activeCount_mul (n : ℕ) (b : ℕ → ℝ) (c : ℝ) (hb : ∀ j, 0 ≤ b j)
    (hc : ∀ j < n, 0 < b j → b j = c) :
    yPart b n = activeCount n b * c := by
  induction n with
  | zero => simp [yPart, activeCount]
  | succ n ih =>
    rw [yPart_succ, activeCount_succ, ih (fun j hj => hc j (by omega))]
    split_ifs with h
    · rw [hc n (by omega) h]; push_cast; ring
    · have : b n = 0 := le_antisymm (not_lt.mp h) (hb n)
      rw [this]; simp

/-- **Equality case, `k`-fold Strang form.** With `k` the number of active slots,
`thirdDefect = 1/(12k²)` iff every active slot `i` has `bᵢ = 1/k` and
`cᵢ = (2j + 1)/(2k)`, where `j` is the number of active slots before `i`. Thus the extremal
compositions are exactly the `k`-fold Strang composition, up to inserting slots with `bᵢ = 0`
(which only split `A`-steps). -/
theorem thirdDefect_eq_iff_kFoldStrang (m : ℕ) (a b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (ha1 : ∑ i ∈ range m, a i = 1) (hb1 : ∑ i ∈ range m, b i = 1) :
    thirdDefect m a b = 1 / (12 * (activeCount m b : ℝ) ^ 2) ↔
      ∀ i ∈ range m, 0 < b i →
        b i = 1 / activeCount m b ∧
          cPart a i = (2 * activeCount i b + 1) / (2 * activeCount m b) := by
  rw [thirdDefect_eq_inv_iff m a b hb ha1 hb1]
  have hk : (0 : ℝ) < activeCount m b := by
    exact_mod_cast Nat.pos_of_ne_zero (activeCount_ne_zero m b hb hb1)
  have key : (∀ i ∈ range m, 0 < b i → b i = 1 / activeCount m b) →
      ∀ i ∈ range m, yPart b i = activeCount i b * (1 / activeCount m b) := by
    intro h i hi
    refine yPart_eq_activeCount_mul i b _ hb fun j hj hbj => h j ?_ hbj
    simp only [Finset.mem_range] at hi ⊢; omega
  constructor
  · intro hc
    have hy := key fun i hi hbi => (hc i hi hbi).1
    intro i hi hbi
    obtain ⟨h1, h2⟩ := hc i hi hbi
    refine ⟨h1, ?_⟩
    have h3 := hy i hi
    simp only [leftHalf, rightHalf, yPart_succ] at h2
    rw [h1, h3] at h2
    field_simp
    field_simp at h2
    linarith
  · intro hc
    have hy := key fun i hi hbi => (hc i hi hbi).1
    intro i hi hbi
    obtain ⟨h1, h2⟩ := hc i hi hbi
    refine ⟨h1, ?_⟩
    simp only [leftHalf, rightHalf, yPart_succ]
    rw [h1, hy i hi, h2]
    field_simp
    ring

/-! ### The `k`-fold Strang composition -/

/-- `A`-steps of the `k`-fold Strang composition in `k + 1` slots:
`1/(2k), 1/k, …, 1/k, 1/(2k)`. -/
noncomputable def strangA (k : ℕ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = k then 1 / (2 * k) else if i < k then 1 / k else 0

/-- `B`-steps of the `k`-fold Strang composition: `1/k` in the first `k` slots, `0` after. -/
noncomputable def strangB (k : ℕ) (i : ℕ) : ℝ := if i < k then 1 / k else 0

theorem strangB_nonneg (k i : ℕ) : 0 ≤ strangB k i := by
  unfold strangB; split_ifs <;> positivity

theorem cPart_strangA (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i < k) :
    cPart (strangA k) i = (2 * i + 1) / (2 * k) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  induction i with
  | zero => simp [cPart, strangA]
  | succ n ih =>
    rw [cPart_eq, show yPart (strangA k) (n + 1) = cPart (strangA k) n by
      simp [cPart, yPart], ih (by omega)]
    have h1 : ¬ (n + 1 = 0 ∨ n + 1 = k) := by omega
    simp only [strangA, h1, ite_false, hi, ite_true]
    push_cast; field_simp; ring

theorem cPart_strangA_last (k : ℕ) (hk : 1 ≤ k) : cPart (strangA k) k = 1 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [cPart_eq, show yPart (strangA (n + 1)) (n + 1) = cPart (strangA (n + 1)) n by
    simp [cPart, yPart], cPart_strangA (n + 1) hk n (by omega)]
  simp only [strangA, or_true, ite_true]
  push_cast; field_simp; ring

theorem yPart_strangB (k : ℕ) (i : ℕ) (hi : i ≤ k) :
    yPart (strangB k) i = i / k := by
  induction i with
  | zero => simp [yPart]
  | succ n ih =>
    rw [yPart_succ, ih (by omega)]
    simp only [strangB, show n < k by omega, ite_true]
    push_cast; ring

theorem activeCount_strangB (k : ℕ) (i : ℕ) (hi : i ≤ k) :
    activeCount i (strangB k) = i := by
  induction i with
  | zero => simp [activeCount]
  | succ n ih =>
    rw [activeCount_succ, ih (by omega)]
    have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    simp only [strangB, show n < k by omega, ite_true]
    simp [hk]

theorem sum_range_odd (n : ℕ) : ∑ i ∈ range n, (2 * (i : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **Sharpness.** The `k`-fold Strang composition
`e^{τA/(2k)} e^{τB/k} e^{τA/k} ⋯ e^{τB/k} e^{τA/(2k)}` (`k + 1` slots, the last with `b = 0`)
has `k` active slots, satisfies the second-order condition `∑ bᵢcᵢ = 1/2`, and has
`thirdDefect = 1/(12k²)`. -/
theorem kFoldStrang_thirdDefect (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ range (k + 1), strangA k i = 1 ∧ ∑ i ∈ range (k + 1), strangB k i = 1 ∧
      activeCount (k + 1) (strangB k) = k ∧
      ∑ i ∈ range (k + 1), strangB k i * cPart (strangA k) i = 1 / 2 ∧
      thirdDefect (k + 1) (strangA k) (strangB k) = 1 / (12 * (k : ℝ) ^ 2) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hA : ∑ i ∈ range (k + 1), strangA k i = 1 := cPart_strangA_last k hk
  have hB : ∑ i ∈ range (k + 1), strangB k i = 1 := by
    have := yPart_succ (strangB k) k
    rw [yPart_strangB k k le_rfl] at this
    simp only [strangB, lt_irrefl, ite_false, add_zero] at this
    rw [show ∑ i ∈ range (k + 1), strangB k i = yPart (strangB k) (k + 1) from rfl, this]
    field_simp
  have hAC : activeCount (k + 1) (strangB k) = k := by
    rw [activeCount_succ, activeCount_strangB k k le_rfl]
    simp [strangB]
  refine ⟨hA, hB, hAC, ?_, ?_⟩
  · rw [Finset.sum_range_succ]
    simp only [strangB, lt_irrefl, ite_false, zero_mul, add_zero]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [if_pos (Finset.mem_range.mp hi), cPart_strangA k hk i (Finset.mem_range.mp hi)]]
    rw [show ∑ i ∈ range k, 1 / (k : ℝ) * ((2 * i + 1) / (2 * k))
        = (∑ i ∈ range k, (2 * (i : ℝ) + 1)) / (2 * k ^ 2) by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by field_simp]
    rw [sum_range_odd]; field_simp
  · have h := (thirdDefect_eq_iff_kFoldStrang (k + 1) (strangA k) (strangB k)
      (strangB_nonneg k) hA hB).mpr
    rw [hAC] at h
    refine h fun i hi hbi => ?_
    have hik : i < k := by
      by_contra hc
      simp [strangB, hc] at hbi
    refine ⟨by simp [strangB, hik], ?_⟩
    rw [cPart_strangA k hk i hik, activeCount_strangB k i hik.le]

/-! ### Convex mixtures -/

/-- **Affinity.** For weights summing to one, the averaged defect is the combination
`(⟨∑bc²⟩ − 1/3) + (⟨∑a(1−Y)²⟩ − 1/3) − 2(⟨∑bc⟩ − 1/2)` of the averaged word residuals. -/
theorem mixture_thirdDefect_eq_residuals (K m : ℕ) (w : ℕ → ℝ) (a b : ℕ → ℕ → ℝ)
    (hw1 : ∑ r ∈ range K, w r = 1) :
    ∑ r ∈ range K, w r * thirdDefect m (a r) (b r)
      = (∑ r ∈ range K, w r * ∑ i ∈ range m, b r i * cPart (a r) i ^ 2 - 1 / 3)
        + (∑ r ∈ range K, w r * ∑ i ∈ range m, a r i * (1 - yPart (b r) i) ^ 2 - 1 / 3)
        - 2 * (∑ r ∈ range K, w r * ∑ i ∈ range m, b r i * cPart (a r) i - 1 / 2) := by
  have : ∑ r ∈ range K, w r * thirdDefect m (a r) (b r)
      = ∑ r ∈ range K, w r * ∑ i ∈ range m, b r i * cPart (a r) i ^ 2
        + ∑ r ∈ range K, w r * ∑ i ∈ range m, a r i * (1 - yPart (b r) i) ^ 2
        - 2 * ∑ r ∈ range K, w r * ∑ i ∈ range m, b r i * cPart (a r) i
        + (∑ r ∈ range K, w r) / 3 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by unfold thirdDefect; ring
  rw [this, hw1]; ring

/-- **Sharp mixture barrier.** Mix compositions with forward `B`-steps, arbitrary real `A`-steps
and at most `k` active slots each, with weights `wᵣ ≥ 0`, `∑ wᵣ = 1`. Then the averaged defect is
at least `1/(12k²)`, and so is the weighted sum of absolute averaged word residuals. -/
theorem convex_mixture_sharp_k_step_barrier (K m k : ℕ) (w : ℕ → ℝ) (a b : ℕ → ℕ → ℝ)
    (hw : ∀ r ∈ range K, 0 ≤ w r) (hw1 : ∑ r ∈ range K, w r = 1)
    (hb : ∀ r ∈ range K, ∀ i, 0 ≤ b r i)
    (ha1 : ∀ r ∈ range K, ∑ i ∈ range m, a r i = 1)
    (hb1 : ∀ r ∈ range K, ∑ i ∈ range m, b r i = 1)
    (hk : ∀ r ∈ range K, activeCount m (b r) ≤ k) :
    1 / (12 * (k : ℝ) ^ 2) ≤ ∑ r ∈ range K, w r * thirdDefect m (a r) (b r) ∧
      1 / (12 * (k : ℝ) ^ 2)
        ≤ |∑ r ∈ range K, w r * ∑ i ∈ range m, b r i * cPart (a r) i ^ 2 - 1 / 3|
          + |∑ r ∈ range K, w r * ∑ i ∈ range m, a r i * (1 - yPart (b r) i) ^ 2 - 1 / 3|
          + 2 * |∑ r ∈ range K, w r * ∑ i ∈ range m, b r i * cPart (a r) i - 1 / 2| := by
  have h1 : 1 / (12 * (k : ℝ) ^ 2) ≤ ∑ r ∈ range K, w r * thirdDefect m (a r) (b r) := by
    calc 1 / (12 * (k : ℝ) ^ 2) = ∑ r ∈ range K, w r * (1 / (12 * (k : ℝ) ^ 2)) := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
          (thirdDefect_ge_inv_of_activeCount_le m k (a r) (b r) (hb r hr) (ha1 r hr) (hb1 r hr)
            (hk r hr)) (hw r hr)
  refine ⟨h1, ?_⟩
  rw [mixture_thirdDefect_eq_residuals K m w a b hw1] at h1
  have := abs_nonneg (∑ r ∈ range K, w r * ∑ i ∈ range m, b r i * cPart (a r) i - 1 / 2)
  have t1 := le_abs_self (∑ r ∈ range K, w r * ∑ i ∈ range m, b r i * cPart (a r) i ^ 2 - 1 / 3)
  have t2 := le_abs_self
    (∑ r ∈ range K, w r * ∑ i ∈ range m, a r i * (1 - yPart (b r) i) ^ 2 - 1 / 3)
  have t3 := neg_abs_le (∑ r ∈ range K, w r * ∑ i ∈ range m, b r i * cPart (a r) i - 1 / 2)
  linarith

/-- **Equality in the mixture barrier.** The averaged defect equals `1/(12k²)` iff every
component with positive weight has exactly `k` active slots and is a `k`-fold Strang
composition in the sense of `thirdDefect_eq_iff_kFoldStrang`. -/
theorem convex_mixture_eq_iff (K m k : ℕ) (w : ℕ → ℝ) (a b : ℕ → ℕ → ℝ)
    (hw : ∀ r ∈ range K, 0 ≤ w r) (hw1 : ∑ r ∈ range K, w r = 1)
    (hb : ∀ r ∈ range K, ∀ i, 0 ≤ b r i)
    (ha1 : ∀ r ∈ range K, ∑ i ∈ range m, a r i = 1)
    (hb1 : ∀ r ∈ range K, ∑ i ∈ range m, b r i = 1)
    (hk : ∀ r ∈ range K, activeCount m (b r) ≤ k) :
    ∑ r ∈ range K, w r * thirdDefect m (a r) (b r) = 1 / (12 * (k : ℝ) ^ 2) ↔
      ∀ r ∈ range K, w r ≠ 0 →
        activeCount m (b r) = k ∧ ∀ i ∈ range m, 0 < b r i →
          b r i = 1 / k ∧ cPart (a r) i = (2 * activeCount i (b r) + 1) / (2 * k) := by
  set c : ℝ := 1 / (12 * (k : ℝ) ^ 2)
  have hge : ∀ r ∈ range K, c ≤ thirdDefect m (a r) (b r) := fun r hr =>
    thirdDefect_ge_inv_of_activeCount_le m k (a r) (b r) (hb r hr) (ha1 r hr) (hb1 r hr) (hk r hr)
  have hsplit : ∑ r ∈ range K, w r * thirdDefect m (a r) (b r) - c
      = ∑ r ∈ range K, w r * (thirdDefect m (a r) (b r) - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  have hnn : ∀ r ∈ range K, 0 ≤ w r * (thirdDefect m (a r) (b r) - c) := fun r hr =>
    mul_nonneg (hw r hr) (by linarith [hge r hr])
  constructor
  · intro hE r hr hwr
    have hz : ∑ r ∈ range K, w r * (thirdDefect m (a r) (b r) - c) = 0 := by
      rw [← hsplit, hE]; ring
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz r hr
    have hT : thirdDefect m (a r) (b r) = c := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hwr
      · linarith
    have hn := activeCount_ne_zero m (b r) (hb r hr) (hb1 r hr)
    have hlow := thirdDefect_ge_inv_activeCount m (a r) (b r) (hb r hr) (ha1 r hr) (hb1 r hr)
    have hAk : activeCount m (b r) = k := by
      by_contra hne
      have hlt : activeCount m (b r) < k := lt_of_le_of_ne (hk r hr) hne
      have h0' : (0 : ℝ) < activeCount m (b r) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hlt' : (activeCount m (b r) : ℝ) < k := by exact_mod_cast hlt
      have : c < 1 / (12 * (activeCount m (b r) : ℝ) ^ 2) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        nlinarith
      linarith
    refine ⟨hAk, ?_⟩
    have := (thirdDefect_eq_iff_kFoldStrang m (a r) (b r) (hb r hr) (ha1 r hr) (hb1 r hr)).mp
      (by rw [hAk]; exact hT)
    rw [hAk] at this
    exact this
  · intro hc
    have hz : ∑ r ∈ range K, w r * (thirdDefect m (a r) (b r) - c) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      by_cases hwr : w r = 0
      · rw [hwr, zero_mul]
      · obtain ⟨hAk, hcond⟩ := hc r hr hwr
        have := (thirdDefect_eq_iff_kFoldStrang m (a r) (b r) (hb r hr) (ha1 r hr) (hb1 r hr)).mpr
          (by rw [hAk]; exact hcond)
        rw [hAk] at this
        rw [this, sub_self, mul_zero]
    linarith

/-! ## 2. Degree-two and degree-three word sums of a composition -/

/-- Coefficient of the word `AB` (an `A`-factor to the left of a `B`-factor). -/
noncomputable def cAB (m : ℕ) (a b : ℕ → ℝ) : ℝ := ∑ i ∈ range m, b i * cPart a i
/-- Coefficient of `BA` for a normalized composition. -/
noncomputable def cBA (m : ℕ) (a b : ℕ → ℝ) : ℝ := ∑ i ∈ range m, b i * (1 - cPart a i)
/-- Coefficient of `AAB`. -/
noncomputable def cAAB (m : ℕ) (a b : ℕ → ℝ) : ℝ := (∑ i ∈ range m, b i * cPart a i ^ 2) / 2
/-- Coefficient of `ABA` for a normalized composition. -/
noncomputable def cABA (m : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, b i * cPart a i * (1 - cPart a i)
/-- Coefficient of `BAA` for a normalized composition. -/
noncomputable def cBAA (m : ℕ) (a b : ℕ → ℝ) : ℝ := (∑ i ∈ range m, b i * (1 - cPart a i) ^ 2) / 2
/-- Coefficient of `ABB` for a normalized composition. -/
noncomputable def cABB (m : ℕ) (a b : ℕ → ℝ) : ℝ := (∑ i ∈ range m, a i * (1 - yPart b i) ^ 2) / 2
/-- Coefficient of `BAB` for a normalized composition. -/
noncomputable def cBAB (m : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, a i * yPart b i * (1 - yPart b i)
/-- Coefficient of `BBA`. -/
noncomputable def cBBA (m : ℕ) (a b : ℕ → ℝ) : ℝ := (∑ i ∈ range m, a i * yPart b i ^ 2) / 2

/-- Exchange of the double sum `∑_{l ≤ j} a_l b_j`. -/
theorem sum_a_tail_eq (m : ℕ) (a b : ℕ → ℝ) :
    ∑ i ∈ range m, a i * (∑ j ∈ range m, b j - yPart b i) = ∑ i ∈ range m, b i * cPart a i := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => b i * cPart a i), ← ih]
    simp only [Finset.sum_range_succ (fun j => b j), yPart_succ]
    have : ∑ i ∈ range n, a i * (∑ j ∈ range n, b j + b n - yPart b i)
        = ∑ i ∈ range n, a i * (∑ j ∈ range n, b j - yPart b i) + b n * ∑ i ∈ range n, a i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, cPart_eq, show yPart b n = ∑ j ∈ range n, b j from rfl,
      show yPart a n = ∑ j ∈ range n, a j from rfl]
    ring

theorem cBA_eq (m : ℕ) (a b : ℕ → ℝ) (hb1 : ∑ i ∈ range m, b i = 1) :
    cBA m a b = 1 - cAB m a b := by
  simp only [cBA, cAB, mul_sub, mul_one, Finset.sum_sub_distrib, hb1]

theorem cABA_eq (m : ℕ) (a b : ℕ → ℝ) : cABA m a b = cAB m a b - 2 * cAAB m a b := by
  simp only [cABA, cAB, cAAB, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun i _ => show b i * cPart a i * cPart a i = b i * cPart a i ^ 2 by
    ring]
  ring

theorem cBAA_eq (m : ℕ) (a b : ℕ → ℝ) (hb1 : ∑ i ∈ range m, b i = 1) :
    cBAA m a b = 1 / 2 - cAB m a b + cAAB m a b := by
  have : ∑ i ∈ range m, b i * (1 - cPart a i) ^ 2
      = ∑ i ∈ range m, b i - 2 * ∑ i ∈ range m, b i * cPart a i
        + ∑ i ∈ range m, b i * cPart a i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [cBAA, cAB, cAAB, this, hb1]; ring

theorem cBAB_eq (m : ℕ) (a b : ℕ → ℝ) (hb1 : ∑ i ∈ range m, b i = 1) :
    cBAB m a b = cAB m a b - 2 * cABB m a b := by
  have h := sum_a_tail_eq m a b
  rw [hb1] at h
  have : ∑ i ∈ range m, a i * yPart b i * (1 - yPart b i)
      = ∑ i ∈ range m, a i * (1 - yPart b i) - ∑ i ∈ range m, a i * (1 - yPart b i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [cBAB, cAB, cABB, this, h]; ring

theorem cBBA_eq (m : ℕ) (a b : ℕ → ℝ) (ha1 : ∑ i ∈ range m, a i = 1)
    (hb1 : ∑ i ∈ range m, b i = 1) :
    cBBA m a b = 1 / 2 - cAB m a b + cABB m a b := by
  have h := sum_a_tail_eq m a b
  rw [hb1] at h
  have : ∑ i ∈ range m, a i * yPart b i ^ 2
      = ∑ i ∈ range m, a i - 2 * ∑ i ∈ range m, a i * (1 - yPart b i)
        + ∑ i ∈ range m, a i * (1 - yPart b i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [cBBA, cAB, cABB, this, h, ha1]; ring

/-- The defect is twice the combination `(c(AAB) − 1/6) + (c(ABB) − 1/6) − (c(AB) − 1/2)`. -/
theorem thirdDefect_eq_word_residuals (m : ℕ) (a b : ℕ → ℝ) :
    thirdDefect m a b
      = 2 * ((cAAB m a b - 1 / 6) + (cABB m a b - 1 / 6) - (cAB m a b - 1 / 2)) := by
  simp only [thirdDefect, cAAB, cABB, cAB]; ring

section Algebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Degree-two part of the word expansion of a normalized composition. -/
noncomputable def secondWordSum (m : ℕ) (a b : ℕ → ℝ) (A B : R) : R :=
  (1 / 2 : ℝ) • (A * A) + cAB m a b • (A * B) + cBA m a b • (B * A) + (1 / 2 : ℝ) • (B * B)

/-- Degree-three part of the word expansion of a normalized composition. -/
noncomputable def thirdWordSum (m : ℕ) (a b : ℕ → ℝ) (A B : R) : R :=
  (1 / 6 : ℝ) • (A * A * A) + cAAB m a b • (A * A * B) + cABA m a b • (A * B * A)
    + cBAA m a b • (B * A * A) + cABB m a b • (A * B * B) + cBAB m a b • (B * A * B)
    + cBBA m a b • (B * B * A) + (1 / 6 : ℝ) • (B * B * B)

/-- Second-order residual: `(c(AB) − 1/2)[A, B]`. -/
theorem secondWordSum_sub (m : ℕ) (a b : ℕ → ℝ) (A B : R) (hb1 : ∑ i ∈ range m, b i = 1) :
    secondWordSum m a b A B - (1 / 2 : ℝ) • ((A + B) * (A + B))
      = (cAB m a b - 1 / 2) • (A * B - B * A) := by
  simp only [secondWordSum, cBA_eq m a b hb1, add_mul, mul_add]
  module

/-- Third-order residual of a normalized composition:
`(c(AAB) − 1/6)[A,[A,B]] + (c(ABB) − 1/6)[B,[B,A]] + (c(AB) − 1/2)(ABA − BAA + BAB − BBA)`. -/
theorem thirdWordSum_sub (m : ℕ) (a b : ℕ → ℝ) (A B : R) (ha1 : ∑ i ∈ range m, a i = 1)
    (hb1 : ∑ i ∈ range m, b i = 1) :
    thirdWordSum m a b A B - (1 / 6 : ℝ) • ((A + B) * (A + B) * (A + B))
      = (cAAB m a b - 1 / 6) • (A * A * B - (2 : ℝ) • (A * B * A) + B * A * A)
        + (cABB m a b - 1 / 6) • (A * B * B - (2 : ℝ) • (B * A * B) + B * B * A)
        + (cAB m a b - 1 / 2) • (A * B * A - B * A * A + B * A * B - B * B * A) := by
  simp only [thirdWordSum, cABA_eq, cBAA_eq m a b hb1, cBAB_eq m a b hb1,
    cBBA_eq m a b ha1 hb1, add_mul, mul_add]
  module

end Algebra

/-! ## 3. Qubit GKSL witness -/

section Qubit

open Matrix Complex

/-- Pauli matrices and the ladder operators `σ₋ = |1⟩⟨0|`, `σ₊ = |0⟩⟨1|`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def lowering : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
def raising : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Rabi drive `ℋρ = −(i/4)[σₓ, ρ]`. -/
noncomputable def rabi (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-I / 4) • (pauliX * ρ - ρ * pauliX)

/-- Amplitude damping `𝒟ρ = 4(σ₋ρσ₊ − ½{σ₊σ₋, ρ})`. -/
noncomputable def decay (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (4 : ℂ) • (lowering * ρ * raising
    - (1 / 2 : ℂ) • (raising * lowering * ρ + ρ * (raising * lowering)))

/-- Bloch coordinates `uₖ = tr(σₖρ)/2`, `σ₀ = 1`. -/
noncomputable def bloch (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  ![trace ρ / 2, trace (pauliX * ρ) / 2, trace (pauliY * ρ) / 2, trace (pauliZ * ρ) / 2]

/-- Bloch matrix of the Rabi drive. -/
noncomputable def Hq : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1 / 2; 0, 0, 1 / 2, 0]

/-- Bloch matrix of the amplitude-damping dissipator. -/
noncomputable def Dq : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, -2, 0, 0; 0, 0, -2, 0; -4, 0, 0, -4]

theorem bloch_rabi (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    bloch (rabi ρ) = (Hq.map ofReal) *ᵥ bloch ρ := by
  ext k
  fin_cases k <;>
  · simp only [bloch, rabi, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
    simp [Hq, pauliX, pauliY, pauliZ]
    first | done | (apply Complex.ext <;> simp <;> ring)

theorem bloch_decay (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    bloch (decay ρ) = (Dq.map ofReal) *ᵥ bloch ρ := by
  ext k
  fin_cases k <;>
  · simp only [bloch, decay, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
    simp [Dq, pauliX, pauliY, pauliZ, lowering, raising]
    first | done | (apply Complex.ext <;> simp <;> ring)

/-- The pure state `ρ₀ = ½(1 + (2σₓ + 2σ_y + σ_z)/3)`. -/
noncomputable def rho0 : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (1 / 3 : ℂ) • ((2 : ℂ) • pauliX + (2 : ℂ) • pauliY + pauliZ))

/-- Bloch vector of `ρ₀`. -/
noncomputable def v0 : Fin 4 → ℝ := ![1 / 2, 1 / 3, 1 / 3, 1 / 6]

theorem rho0_trace : trace rho0 = 1 := by
  simp only [rho0, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
  simp [pauliX, pauliY, pauliZ]
  first | done | (apply Complex.ext <;> simp <;> ring)

/-- `ρ₀` is Hermitian, so (with `rho0_trace` and `rho0_mul_self`) it is a rank-one projection,
that is, a pure state. -/
theorem rho0_isHermitian : rho0.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [rho0, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, smul_eq_mul]
    simp [pauliX, pauliY, pauliZ]
    first | done | (apply Complex.ext <;> simp <;> ring)

theorem rho0_mul_self : rho0 * rho0 = rho0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [rho0, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
    simp [pauliX, pauliY, pauliZ]
    first | done | (apply Complex.ext <;> simp <;> ring)

theorem bloch_rho0 : bloch rho0 = fun k => (v0 k : ℂ) := by
  ext k
  fin_cases k <;>
  · simp only [bloch, rho0, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
    simp [v0, pauliX, pauliY, pauliZ]
    first | done | (apply Complex.ext <;> simp <;> ring)

/-- The test functional `g(u) = −u_y + 2u_z`. -/
def gFun (u : Fin 4 → ℝ) : ℝ := -u 2 + 2 * u 3

theorem gFun_add (u v : Fin 4 → ℝ) : gFun (u + v) = gFun u + gFun v := by
  simp only [gFun, Pi.add_apply]; ring

theorem gFun_smul (s : ℝ) (u : Fin 4 → ℝ) : gFun (s • u) = s * gFun u := by
  simp only [gFun, Pi.smul_apply, smul_eq_mul]; ring

theorem gFun_sub (u v : Fin 4 → ℝ) : gFun (u - v) = gFun u - gFun v := by
  simp only [gFun, Pi.sub_apply]; ring

theorem gFun_mulVec_sum (s : Finset ℕ) (w : ℕ → ℝ) (M : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (v : Fin 4 → ℝ) :
    gFun ((∑ r ∈ s, w r • M r) *ᵥ v) = ∑ r ∈ s, w r * gFun (M r *ᵥ v) := by
  refine Finset.induction_on s (by simp [gFun]) ?_
  intro x s hx ih
  rw [Finset.sum_insert hx, Finset.sum_insert hx, Matrix.add_mulVec, gFun_add,
    Matrix.smul_mulVec, gFun_smul, ih]

/-- `[Ĥ, D̂] u₀ = (0, 0, 7/6, 1/3)`. -/
theorem vecX : (Hq * Dq - Dq * Hq) *ᵥ v0 = ![0, 0, 7 / 6, 1 / 3] := by
  ext k; fin_cases k <;>
    simp [Hq, Dq, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.sub_apply] <;> norm_num

/-- `[Ĥ, [Ĥ, D̂]] u₀ = (0, 0, −1/3, 2/3)`. -/
theorem vecY : (Hq * Hq * Dq - (2 : ℝ) • (Hq * Dq * Hq) + Dq * Hq * Hq) *ᵥ v0
    = ![0, 0, -1 / 3, 2 / 3] := by
  ext k; fin_cases k <;>
    simp [Hq, Dq, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.add_apply] <;> norm_num

/-- `[D̂, [D̂, Ĥ]] u₀ = (0, 0, −1/3, 2/3)`, the same vector as `vecY`. -/
theorem vecZ : (Hq * Dq * Dq - (2 : ℝ) • (Dq * Hq * Dq) + Dq * Dq * Hq) *ᵥ v0
    = ![0, 0, -1 / 3, 2 / 3] := by
  ext k; fin_cases k <;>
    simp [Hq, Dq, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.add_apply] <;> norm_num

/-- `(ĤD̂Ĥ − D̂ĤĤ + D̂ĤD̂ − D̂D̂Ĥ) u₀ = (0, 0, −13/6, −17/12)`. -/
theorem vecW : (Hq * Dq * Hq - Dq * Hq * Hq + Dq * Hq * Dq - Dq * Dq * Hq) *ᵥ v0
    = ![0, 0, -13 / 6, -17 / 12] := by
  ext k; fin_cases k <;>
    simp [Hq, Dq, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.add_apply] <;> norm_num

theorem g_comm : gFun ((Hq * Dq - Dq * Hq) *ᵥ v0) = -1 / 2 := by
  simp [gFun, Hq, Dq, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
    Matrix.sub_apply]; norm_num

theorem g_AAB : gFun ((Hq * Hq * Dq - (2 : ℝ) • (Hq * Dq * Hq) + Dq * Hq * Hq) *ᵥ v0) = 5 / 3 := by
  simp [gFun, Hq, Dq, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.add_apply]; norm_num

theorem g_ABB : gFun ((Hq * Dq * Dq - (2 : ℝ) • (Dq * Hq * Dq) + Dq * Dq * Hq) *ᵥ v0) = 5 / 3 := by
  simp [gFun, Hq, Dq, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.add_apply]; norm_num

theorem g_mixed :
    gFun ((Hq * Dq * Hq - Dq * Hq * Hq + Dq * Hq * Dq - Dq * Dq * Hq) *ᵥ v0) = -2 / 3 := by
  simp [gFun, Hq, Dq, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.add_apply]; norm_num

/-- **Single composition.** For a normalized composition of `e^{aτℋ}` and `e^{bτ𝒟}`, the word
residuals `R₂, R₃` applied to `ρ₀` satisfy `g(R₃) + 2g(R₂) = (5/6) · thirdDefect`. -/
theorem qubit_word_residual_identity (m : ℕ) (a b : ℕ → ℝ) (ha1 : ∑ i ∈ range m, a i = 1)
    (hb1 : ∑ i ∈ range m, b i = 1) :
    gFun ((thirdWordSum m a b Hq Dq - (1 / 6 : ℝ) • ((Hq + Dq) * (Hq + Dq) * (Hq + Dq))) *ᵥ v0)
      + 2 * gFun ((secondWordSum m a b Hq Dq - (1 / 2 : ℝ) • ((Hq + Dq) * (Hq + Dq))) *ᵥ v0)
      = 5 / 6 * thirdDefect m a b := by
  rw [thirdWordSum_sub m a b Hq Dq ha1 hb1, secondWordSum_sub m a b Hq Dq hb1,
    Matrix.add_mulVec, Matrix.add_mulVec, gFun_add, gFun_add, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, gFun_smul,
    gFun_smul, gFun_smul, gFun_smul, g_AAB, g_ABB, g_mixed, g_comm,
    thirdDefect_eq_word_residuals]
  ring

/-- **Qubit GKSL lower bound at the level of word residuals.** Mix normalized compositions of
`e^{aτℋ}` (`a` real) and `e^{bτ𝒟}` (`b ≥ 0`), each with at most `k` active `𝒟`-steps, with
weights `wᵣ ≥ 0`, `∑ wᵣ = 1`. Let `R₂, R₃` be the second- and third-order word residuals of the
mixture against `e^{τ(ℋ+𝒟)}`, applied to `ρ₀`. Then `g(R₃) + 2g(R₂) = (5/6)⟨thirdDefect⟩` and
`|g(R₃)| + 2|g(R₂)| ≥ 5/(72k²)`; for mixtures satisfying the second-order condition `R₂ = 0`,
`|g(R₃)| ≥ 5/(72k²)`. -/
theorem qubit_gksl_mixture_word_residual_lower_bound (K m k : ℕ) (w : ℕ → ℝ)
    (a b : ℕ → ℕ → ℝ) (hw : ∀ r ∈ range K, 0 ≤ w r) (hw1 : ∑ r ∈ range K, w r = 1)
    (hb : ∀ r ∈ range K, ∀ i, 0 ≤ b r i)
    (ha1 : ∀ r ∈ range K, ∑ i ∈ range m, a r i = 1)
    (hb1 : ∀ r ∈ range K, ∑ i ∈ range m, b r i = 1)
    (hk : ∀ r ∈ range K, activeCount m (b r) ≤ k) :
    let R2 := (∑ r ∈ range K, w r • secondWordSum m (a r) (b r) Hq Dq
      - (1 / 2 : ℝ) • ((Hq + Dq) * (Hq + Dq))) *ᵥ v0
    let R3 := (∑ r ∈ range K, w r • thirdWordSum m (a r) (b r) Hq Dq
      - (1 / 6 : ℝ) • ((Hq + Dq) * (Hq + Dq) * (Hq + Dq))) *ᵥ v0
    gFun R3 + 2 * gFun R2 = 5 / 6 * ∑ r ∈ range K, w r * thirdDefect m (a r) (b r) ∧
      5 / (72 * (k : ℝ) ^ 2) ≤ |gFun R3| + 2 * |gFun R2| ∧
      (R2 = 0 → 5 / (72 * (k : ℝ) ^ 2) ≤ |gFun R3|) := by
  intro R2 R3
  have hsplit : ∀ (P : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (E : Matrix (Fin 4) (Fin 4) ℝ),
      ∑ r ∈ range K, w r • P r - E = ∑ r ∈ range K, w r • (P r - E) := by
    intro P E
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
  have hR3 : gFun R3 = ∑ r ∈ range K, w r * gFun ((thirdWordSum m (a r) (b r) Hq Dq
      - (1 / 6 : ℝ) • ((Hq + Dq) * (Hq + Dq) * (Hq + Dq))) *ᵥ v0) := by
    simp only [R3]; rw [hsplit, gFun_mulVec_sum]
  have hR2 : gFun R2 = ∑ r ∈ range K, w r * gFun ((secondWordSum m (a r) (b r) Hq Dq
      - (1 / 2 : ℝ) • ((Hq + Dq) * (Hq + Dq))) *ᵥ v0) := by
    simp only [R2]; rw [hsplit, gFun_mulVec_sum]
  have hid : gFun R3 + 2 * gFun R2 = 5 / 6 * ∑ r ∈ range K, w r * thirdDefect m (a r) (b r) := by
    rw [hR3, hR2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have h := qubit_word_residual_identity m (a r) (b r) (ha1 r hr) (hb1 r hr)
    linear_combination w r * h
  have hlow := (convex_mixture_sharp_k_step_barrier K m k w a b hw hw1 hb ha1 hb1 hk).1
  have hbound : 5 / (72 * (k : ℝ) ^ 2) ≤ gFun R3 + 2 * gFun R2 := by
    rw [hid]
    have : 5 / (72 * (k : ℝ) ^ 2) = 5 / 6 * (1 / (12 * (k : ℝ) ^ 2)) := by
      rcases eq_or_ne (k : ℝ) 0 with h | h
      · rw [h]; simp
      · field_simp; ring
    rw [this]; linarith
  refine ⟨hid, ?_, ?_⟩
  · have := le_abs_self (gFun R3)
    have := le_abs_self (gFun R2)
    linarith
  · intro h0
    have : gFun R2 = 0 := by rw [h0]; simp [gFun]
    rw [this] at hbound
    linarith [le_abs_self (gFun R3)]

/-! ### Linear independence of the second-order products and a second test functional -/

/-- **The four products `Ĥ², D̂², ĤD̂, D̂Ĥ` are linearly independent** in `ℝ^{4×4}`. Hence a mixture
whose operator-level second-order Taylor coefficient matches `(Ĥ + D̂)²/2` has averaged squared
step sums equal to `1` (used in the normalization remark of the paper). -/
theorem Hq_Dq_products_linearIndependent (α β γ δ : ℝ)
    (h : α • (Hq * Hq) + β • (Dq * Dq) + γ • (Hq * Dq) + δ • (Dq * Hq) = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
  have e11 := congrFun (congrFun h 1) 1
  have e20 := congrFun (congrFun h 2) 0
  have e23 := congrFun (congrFun h 2) 3
  have e22 := congrFun (congrFun h 2) 2
  simp [Hq, Dq, Matrix.mul_apply, Fin.sum_univ_four] at e11 e20 e23 e22
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The functional `ℓ₀(u) = −2u_y + 7u_z`, which annihilates `[Ĥ, D̂]u₀`. -/
def lFun0 (u : Fin 4 → ℝ) : ℝ := -2 * u 2 + 7 * u 3

/-- The functional `p(u) = (3/4)u_y + (3/8)u_z`, with `p([Ĥ, D̂]u₀) = 1`. -/
noncomputable def pFun (u : Fin 4 → ℝ) : ℝ := 3 / 4 * u 2 + 3 / 8 * u 3

theorem lFun0_add (u v : Fin 4 → ℝ) : lFun0 (u + v) = lFun0 u + lFun0 v := by
  simp only [lFun0, Pi.add_apply]; ring

theorem lFun0_smul (s : ℝ) (u : Fin 4 → ℝ) : lFun0 (s • u) = s * lFun0 u := by
  simp only [lFun0, Pi.smul_apply, smul_eq_mul]; ring

theorem pFun_smul (s : ℝ) (u : Fin 4 → ℝ) : pFun (s • u) = s * pFun u := by
  simp only [pFun, Pi.smul_apply, smul_eq_mul]; ring

theorem l0_comm : lFun0 ((Hq * Dq - Dq * Hq) *ᵥ v0) = 0 := by
  rw [vecX]; simp [lFun0]; norm_num

theorem p_comm : pFun ((Hq * Dq - Dq * Hq) *ᵥ v0) = 1 := by
  rw [vecX]; simp [pFun]; norm_num

theorem l0_AAB :
    lFun0 ((Hq * Hq * Dq - (2 : ℝ) • (Hq * Dq * Hq) + Dq * Hq * Hq) *ᵥ v0) = 16 / 3 := by
  rw [vecY]; simp [lFun0]; norm_num

theorem l0_ABB :
    lFun0 ((Hq * Dq * Dq - (2 : ℝ) • (Dq * Hq * Dq) + Dq * Dq * Hq) *ᵥ v0) = 16 / 3 := by
  rw [vecZ]; simp [lFun0]; norm_num

theorem l0_mixed :
    lFun0 ((Hq * Dq * Hq - Dq * Hq * Hq + Dq * Hq * Dq - Dq * Dq * Hq) *ᵥ v0) = -67 / 12 := by
  rw [vecW]; simp [lFun0]; norm_num

/-- **Second qubit identity.** For a normalized composition, with `R₂, R₃` the second- and
third-order word residuals applied to `ρ₀`: `ℓ₀(R₂) = 0` and `ℓ₀(R₃) + p(R₂)/4 = (8/3)·thirdDefect`.
Thus the `τ`-dependent functional `ℓ₀ + (τ/4)p` sends `τ²R₂ + τ³R₃` to `(8/3)τ³·thirdDefect` up to
a term `(τ⁴/4)p(R₃)`. -/
theorem qubit_word_residual_identity_l0 (m : ℕ) (a b : ℕ → ℝ) (ha1 : ∑ i ∈ range m, a i = 1)
    (hb1 : ∑ i ∈ range m, b i = 1) :
    lFun0 ((secondWordSum m a b Hq Dq - (1 / 2 : ℝ) • ((Hq + Dq) * (Hq + Dq))) *ᵥ v0) = 0 ∧
      lFun0 ((thirdWordSum m a b Hq Dq
          - (1 / 6 : ℝ) • ((Hq + Dq) * (Hq + Dq) * (Hq + Dq))) *ᵥ v0)
        + 1 / 4 * pFun ((secondWordSum m a b Hq Dq
          - (1 / 2 : ℝ) • ((Hq + Dq) * (Hq + Dq))) *ᵥ v0)
        = 8 / 3 * thirdDefect m a b := by
  rw [secondWordSum_sub m a b Hq Dq hb1, thirdWordSum_sub m a b Hq Dq ha1 hb1]
  refine ⟨?_, ?_⟩
  · rw [Matrix.smul_mulVec, lFun0_smul, l0_comm, mul_zero]
  · rw [Matrix.add_mulVec, Matrix.add_mulVec, lFun0_add, lFun0_add, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, lFun0_smul, lFun0_smul,
      lFun0_smul, pFun_smul, l0_AAB, l0_ABB, l0_mixed, p_comm, thirdDefect_eq_word_residuals]
    ring

end Qubit

end ChernoffProductNotes.PositivityMixtureSharp

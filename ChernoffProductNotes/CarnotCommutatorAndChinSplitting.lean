import Mathlib

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# The Carnot commutator step and Chin's positive fourth-order splitting

On an arbitrary Banach algebra `𝔸` over `ℝ` (in particular `𝔸 = E →L[ℝ] E` for a Banach space
`E`):

1. **The hypoelliptic direction.** The group-commutator Chernoff step
   `carnotStep X Y τ = e^{√τ X} e^{√τ Y} e^{−√τ X} e^{−√τ Y}` satisfies
   `‖carnotStep X Y τ − 1 − τ(XY − YX)‖ ≤ C_{XY} τ√τ` for `τ ∈ [0, 1]`, hence
   `τ⁻¹(carnotStep X Y τ − 1) → [X, Y]` in norm. The root-free loop
   `(1 + √τX)(1 + √τY)(1 − √τX)(1 − √τY)` does not have this property (formal counterexample on
   `𝔸 = ℝ`), because `1 − √τX` inverts `1 + √τX` only to first order.

2. **Chin's positive fourth-order splitting.** With positive weights `1/6, 1/2, 2/3, 1/2, 1/6` and
   the corrected middle exponent `(2τ/3)V + (τ³/72)[V, [T, V]]`, the scheme reproduces
   `e^{τ(T+V)}` through order `τ⁴` (identity in `𝔸[τ]/(τ⁵)` for arbitrary `T, V`) and the operator
   defect is `O(τ⁵)`. Splitting the middle exponential into `e^{(2τ/3)V} e^{(τ³/72)[V,[T,V]]}`
   preserves this under `[V, [V, [T, V]]] = 0`; a non-degenerate `2 × 2` instance is included.

References: S. A. Chin, Phys. Lett. A 226 (1997); Q. Sheng, IMA J. Numer. Anal. 9 (1989);
M. Suzuki, J. Math. Phys. 32 (1991); L. Hörmander, Acta Math. 119 (1967).
-/

open Filter Topology

namespace ChernoffProductNotes.CarnotChin

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-! ## Part I. Remainder estimates for the exponential series -/

/-- Tail estimate of the exponential series: for `m ≥ 1`,
`‖e^Z - ∑_{k<m} Z^k / k!‖ ≤ ‖Z‖^m e^{‖Z‖}`. -/
theorem exp_sub_partialSum_le (Z : 𝔸) (m : ℕ) (hm : 1 ≤ m) :
    ‖NormedSpace.exp Z - ∑ k ∈ Finset.range m, (k.factorial : ℝ)⁻¹ • Z ^ k‖
      ≤ ‖Z‖ ^ m * Real.exp ‖Z‖ := by
  have hs : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • Z ^ k) :=
    NormedSpace.expSeries_summable' Z
  have hexp : NormedSpace.exp Z = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • Z ^ k := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  rw [hexp, ← hs.sum_add_tsum_nat_add m, add_sub_cancel_left]
  have hb : ∀ k : ℕ, ‖((k + m).factorial : ℝ)⁻¹ • Z ^ (k + m)‖
      ≤ ‖Z‖ ^ m * (‖Z‖ ^ k / k.factorial) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖Z ^ (k + m)‖ ≤ ‖Z‖ ^ (k + m) := norm_pow_le' Z (by omega)
    have h2 : ((k + m).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k m)
    calc ((k + m).factorial : ℝ)⁻¹ * ‖Z ^ (k + m)‖
        ≤ (k.factorial : ℝ)⁻¹ * ‖Z‖ ^ (k + m) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = ‖Z‖ ^ m * (‖Z‖ ^ k / k.factorial) := by rw [pow_add]; ring
  have hg : Summable (fun k : ℕ => ‖Z‖ ^ m * (‖Z‖ ^ k / k.factorial)) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hn : Summable (fun k : ℕ => ‖((k + m).factorial : ℝ)⁻¹ • Z ^ (k + m)‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc ‖∑' k : ℕ, ((k + m).factorial : ℝ)⁻¹ • Z ^ (k + m)‖
      ≤ ∑' k : ℕ, ‖((k + m).factorial : ℝ)⁻¹ • Z ^ (k + m)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k : ℕ, ‖Z‖ ^ m * (‖Z‖ ^ k / k.factorial) := Summable.tsum_le_tsum hb hn hg
    _ = ‖Z‖ ^ m * Real.exp ‖Z‖ := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
        simp only [div_eq_inv_mul, smul_eq_mul]

/-- First-order remainder: `‖e^Z - 1‖ ≤ ‖Z‖ e^{‖Z‖}`. -/
theorem norm_exp_sub_one_le (Z : 𝔸) :
    ‖NormedSpace.exp Z - 1‖ ≤ ‖Z‖ * Real.exp ‖Z‖ := by
  have h := exp_sub_partialSum_le Z 1 le_rfl
  simpa using h

/-- Second-order remainder: `‖e^Z - 1 - Z‖ ≤ ‖Z‖² e^{‖Z‖}`. -/
theorem norm_exp_sub_one_sub_le (Z : 𝔸) :
    ‖NormedSpace.exp Z - 1 - Z‖ ≤ ‖Z‖ ^ 2 * Real.exp ‖Z‖ := by
  have h := exp_sub_partialSum_le Z 2 (by norm_num)
  simpa [Finset.sum_range_succ, sub_sub] using h

/-- `e^Z e^{-Z} = 1`. -/
theorem exp_mul_exp_neg (Z : 𝔸) : NormedSpace.exp Z * NormedSpace.exp (-Z) = 1 := by
  have hr : ∀ w : 𝔸, w ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℝ 𝔸).radius := fun w => by
    rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (Commute.neg_right (Commute.refl Z)) (hr Z)
    (hr (-Z)), add_neg_cancel, NormedSpace.exp_zero]

/-! ## Part II. The Carnot commutator step -/

/-- The group-commutator Chernoff step on the Carnot group of type `(2, 3)`:
`e^{√τ X} e^{√τ Y} e^{-√τ X} e^{-√τ Y}`. -/
noncomputable def carnotStep (X Y : 𝔸) (τ : ℝ) : 𝔸 :=
  NormedSpace.exp (Real.sqrt τ • X) * NormedSpace.exp (Real.sqrt τ • Y) *
    NormedSpace.exp (-Real.sqrt τ • X) * NormedSpace.exp (-Real.sqrt τ • Y)

/-- The explicit constant in the Carnot tangency estimate. -/
noncomputable def carnotConst (X Y : 𝔸) : ℝ :=
  2 * ‖X‖ * ‖Y‖ * Real.exp ‖X‖ * Real.exp ‖Y‖ *
      (‖X‖ * ‖Y‖ * Real.exp ‖X‖ * Real.exp ‖Y‖ + ‖X‖ * Real.exp ‖X‖ + ‖Y‖ * Real.exp ‖Y‖)
    + 2 * ‖X‖ * ‖Y‖ ^ 2 * Real.exp ‖Y‖ + 2 * ‖X‖ ^ 2 * ‖Y‖ * Real.exp ‖X‖
    + 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 * Real.exp ‖X‖ * Real.exp ‖Y‖

theorem carnotConst_nonneg (X Y : 𝔸) : 0 ≤ carnotConst X Y := by
  unfold carnotConst; positivity

/-- Pure ring identity behind the commutator expansion. -/
theorem commutator_perturb_identity {R : Type*} [Ring R] (x y α β : R) :
    (x + α) * (y + β) - (y + β) * (x + α) - (x * y - y * x)
      = (x * β - β * x) + (α * y - y * α) + (α * β - β * α) := by
  noncomm_ring

/-- Ring identity for the root-free loop `(1 + x)(1 + y)(1 - x)(1 - y)`. -/
theorem polyLoop_atom_identity {R : Type*} [Ring R] (x y : R) :
    (1 + x) * (1 + y) * (1 - x) * (1 - y)
      = 1 + (x * y - y * x - x ^ 2 - y ^ 2) + ((x + y) * (x * y) - (x * y) * (x + y))
        + (x * y) * (x * y) := by
  noncomm_ring

/-- **Carnot commutator step tangency** (`O(τ^{3/2})` estimate). For `τ ∈ [0, 1]`,
`‖e^{√τX} e^{√τY} e^{-√τX} e^{-√τY} - 1 - τ • [X, Y]‖ ≤ C_{XY} · τ √τ`. -/
theorem carnot_commutator_step_tangency (X Y : 𝔸) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖carnotStep X Y τ - 1 - τ • (X * Y - Y * X)‖ ≤ carnotConst X Y * (τ * Real.sqrt τ) := by
  set s := Real.sqrt τ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg τ
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hτ1
  have hss : s * s = τ := Real.mul_self_sqrt hτ0
  set a := ‖X‖ with ha
  set b := ‖Y‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  set ea := Real.exp a with hea
  set eb := Real.exp b with heb
  have hea0 : 0 ≤ ea := (Real.exp_pos a).le
  have heb0 : 0 ≤ eb := (Real.exp_pos b).le
  set x : 𝔸 := s • X with hx
  set y : 𝔸 := s • Y with hy
  have hxn : ‖x‖ = s * a := by rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
  have hyn : ‖y‖ = s * b := by rw [hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
  have hsa : s * a ≤ a := by nlinarith
  have hsb : s * b ≤ b := by nlinarith
  have hexa : Real.exp (s * a) ≤ ea := Real.exp_le_exp.mpr hsa
  have hexb : Real.exp (s * b) ≤ eb := Real.exp_le_exp.mpr hsb
  set A := NormedSpace.exp x with hA
  set B := NormedSpace.exp y with hB
  set A' := NormedSpace.exp (-x) with hA'
  set B' := NormedSpace.exp (-y) with hB'
  have hstep : carnotStep X Y τ = A * B * A' * B' := by
    simp only [carnotStep, neg_smul, hA, hB, hA', hB', hx, hy, hs]
  -- first-order bounds
  have hp : ‖A - 1‖ ≤ s * a * ea := by
    calc ‖A - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ := norm_exp_sub_one_le x
      _ = s * a * Real.exp (s * a) := by rw [hxn]
      _ ≤ s * a * ea := mul_le_mul_of_nonneg_left hexa (by positivity)
  have hq : ‖B - 1‖ ≤ s * b * eb := by
    calc ‖B - 1‖ ≤ ‖y‖ * Real.exp ‖y‖ := norm_exp_sub_one_le y
      _ = s * b * Real.exp (s * b) := by rw [hyn]
      _ ≤ s * b * eb := mul_le_mul_of_nonneg_left hexb (by positivity)
  have hp' : ‖A' - 1‖ ≤ s * a * ea := by
    calc ‖A' - 1‖ ≤ ‖-x‖ * Real.exp ‖-x‖ := norm_exp_sub_one_le (-x)
      _ = s * a * Real.exp (s * a) := by rw [norm_neg, hxn]
      _ ≤ s * a * ea := mul_le_mul_of_nonneg_left hexa (by positivity)
  have hq' : ‖B' - 1‖ ≤ s * b * eb := by
    calc ‖B' - 1‖ ≤ ‖-y‖ * Real.exp ‖-y‖ := norm_exp_sub_one_le (-y)
      _ = s * b * Real.exp (s * b) := by rw [norm_neg, hyn]
      _ ≤ s * b * eb := mul_le_mul_of_nonneg_left hexb (by positivity)
  -- second-order bounds
  set α := A - 1 - x with hα
  set β := B - 1 - y with hβ
  have hαn : ‖α‖ ≤ s ^ 2 * a ^ 2 * ea := by
    calc ‖α‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := norm_exp_sub_one_sub_le x
      _ = s ^ 2 * a ^ 2 * Real.exp (s * a) := by rw [hxn]; ring
      _ ≤ s ^ 2 * a ^ 2 * ea := mul_le_mul_of_nonneg_left hexa (by positivity)
  have hβn : ‖β‖ ≤ s ^ 2 * b ^ 2 * eb := by
    calc ‖β‖ ≤ ‖y‖ ^ 2 * Real.exp ‖y‖ := norm_exp_sub_one_sub_le y
      _ = s ^ 2 * b ^ 2 * Real.exp (s * b) := by rw [hyn]; ring
      _ ≤ s ^ 2 * b ^ 2 * eb := mul_le_mul_of_nonneg_left hexb (by positivity)
  -- algebra
  have hAA' : A * A' = 1 := exp_mul_exp_neg x
  have hBB' : B * B' = 1 := exp_mul_exp_neg y
  have hBA : B * A * A' * B' = 1 := by rw [mul_assoc B A A', hAA', mul_one, hBB']
  have hcomm : A * B - B * A = (A - 1) * (B - 1) - (B - 1) * (A - 1) := by noncomm_ring
  have hA1 : A - 1 = x + α := by rw [hα]; abel
  have hB1 : B - 1 = y + β := by rw [hβ]; abel
  have hdef : A * B - B * A - (x * y - y * x)
      = (x * β - β * x) + (α * y - y * α) + (α * β - β * α) := by
    rw [hcomm, hA1, hB1]; exact commutator_perturb_identity x y α β
  have hxy : x * y - y * x = τ • (X * Y - Y * X) := by
    rw [hx, hy, smul_mul_smul_comm, smul_mul_smul_comm, hss, ← smul_sub]
  have hmain : carnotStep X Y τ - 1 - τ • (X * Y - Y * X)
      = (A * B - B * A) * (A' * B' - 1) + (A * B - B * A - (x * y - y * x)) := by
    rw [hstep, ← hxy]
    have : A * B * A' * B' - 1 = (A * B - B * A) * (A' * B') := by
      rw [sub_mul, ← hBA]; simp only [mul_assoc]
    rw [this]; noncomm_ring
  -- norm estimates
  have hc1 : ‖A * B - B * A‖ ≤ s ^ 2 * (2 * a * b * ea * eb) := by
    rw [hcomm]
    calc ‖(A - 1) * (B - 1) - (B - 1) * (A - 1)‖
        ≤ ‖A - 1‖ * ‖B - 1‖ + ‖B - 1‖ * ‖A - 1‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (s * a * ea) * (s * b * eb) + (s * b * eb) * (s * a * ea) := by gcongr
      _ = s ^ 2 * (2 * a * b * ea * eb) := by ring
  have hc2 : ‖A' * B' - 1‖ ≤ s * (a * b * ea * eb + a * ea + b * eb) := by
    have hid : A' * B' - 1 = (A' - 1) * (B' - 1) + (A' - 1) + (B' - 1) := by noncomm_ring
    rw [hid]
    calc ‖(A' - 1) * (B' - 1) + (A' - 1) + (B' - 1)‖
        ≤ ‖A' - 1‖ * ‖B' - 1‖ + ‖A' - 1‖ + ‖B' - 1‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_mul_le _ _) le_rfl)) le_rfl)
      _ ≤ (s * a * ea) * (s * b * eb) + s * a * ea + s * b * eb := by gcongr
      _ ≤ s * (a * b * ea * eb + a * ea + b * eb) := by
          have : s * s ≤ s := by nlinarith
          have hk : 0 ≤ a * b * ea * eb := by positivity
          nlinarith
  have hc3 : ‖A * B - B * A - (x * y - y * x)‖
      ≤ s ^ 3 * (2 * a * b ^ 2 * eb + 2 * a ^ 2 * b * ea + 2 * a ^ 2 * b ^ 2 * ea * eb) := by
    rw [hdef]
    have h1 : ‖x * β - β * x‖ ≤ 2 * (s * a) * (s ^ 2 * b ^ 2 * eb) := by
      calc ‖x * β - β * x‖ ≤ ‖x‖ * ‖β‖ + ‖β‖ * ‖x‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ (s * a) * (s ^ 2 * b ^ 2 * eb) + (s ^ 2 * b ^ 2 * eb) * (s * a) := by
            rw [hxn]; gcongr
        _ = 2 * (s * a) * (s ^ 2 * b ^ 2 * eb) := by ring
    have h2 : ‖α * y - y * α‖ ≤ 2 * (s ^ 2 * a ^ 2 * ea) * (s * b) := by
      calc ‖α * y - y * α‖ ≤ ‖α‖ * ‖y‖ + ‖y‖ * ‖α‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ (s ^ 2 * a ^ 2 * ea) * (s * b) + (s * b) * (s ^ 2 * a ^ 2 * ea) := by
            rw [hyn]; gcongr
        _ = 2 * (s ^ 2 * a ^ 2 * ea) * (s * b) := by ring
    have h3 : ‖α * β - β * α‖ ≤ 2 * (s ^ 2 * a ^ 2 * ea) * (s ^ 2 * b ^ 2 * eb) := by
      calc ‖α * β - β * α‖ ≤ ‖α‖ * ‖β‖ + ‖β‖ * ‖α‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ (s ^ 2 * a ^ 2 * ea) * (s ^ 2 * b ^ 2 * eb)
            + (s ^ 2 * b ^ 2 * eb) * (s ^ 2 * a ^ 2 * ea) := by gcongr
        _ = 2 * (s ^ 2 * a ^ 2 * ea) * (s ^ 2 * b ^ 2 * eb) := by ring
    have hs4 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
    have hk : 0 ≤ a ^ 2 * b ^ 2 * ea * eb := by positivity
    calc ‖(x * β - β * x) + (α * y - y * α) + (α * β - β * α)‖
        ≤ ‖x * β - β * x‖ + ‖α * y - y * α‖ + ‖α * β - β * α‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * (s * a) * (s ^ 2 * b ^ 2 * eb) + 2 * (s ^ 2 * a ^ 2 * ea) * (s * b)
          + 2 * (s ^ 2 * a ^ 2 * ea) * (s ^ 2 * b ^ 2 * eb) := by gcongr
      _ = s ^ 3 * (2 * a * b ^ 2 * eb + 2 * a ^ 2 * b * ea) + s ^ 4 * (2 * (a ^ 2 * b ^ 2 * ea * eb)) := by
          ring
      _ ≤ s ^ 3 * (2 * a * b ^ 2 * eb + 2 * a ^ 2 * b * ea) + s ^ 3 * (2 * (a ^ 2 * b ^ 2 * ea * eb)) := by
          gcongr
      _ = s ^ 3 * (2 * a * b ^ 2 * eb + 2 * a ^ 2 * b * ea + 2 * a ^ 2 * b ^ 2 * ea * eb) := by ring
  have hs3 : s ^ 3 = τ * Real.sqrt τ := by
    have h3 : s ^ 3 = (s * s) * s := by ring
    rw [h3, hss]
  rw [hmain]
  calc ‖(A * B - B * A) * (A' * B' - 1) + (A * B - B * A - (x * y - y * x))‖
      ≤ ‖A * B - B * A‖ * ‖A' * B' - 1‖ + ‖A * B - B * A - (x * y - y * x)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
    _ ≤ (s ^ 2 * (2 * a * b * ea * eb)) * (s * (a * b * ea * eb + a * ea + b * eb))
        + s ^ 3 * (2 * a * b ^ 2 * eb + 2 * a ^ 2 * b * ea + 2 * a ^ 2 * b ^ 2 * ea * eb) := by
        gcongr
    _ = carnotConst X Y * s ^ 3 := by
        simp only [carnotConst, ← ha, ← hb, ← hea, ← heb]; ring
    _ = carnotConst X Y * (τ * Real.sqrt τ) := by rw [hs3]

/-- **Birth of the bracket in operator norm**: `τ⁻¹ (carnotStep X Y τ - 1) → X Y - Y X`
as `τ → 0⁺`. -/
theorem carnot_commutator_step_tendsto (X Y : 𝔸) :
    Tendsto (fun τ : ℝ => τ⁻¹ • (carnotStep X Y τ - 1)) (𝓝[>] 0) (𝓝 (X * Y - Y * X)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hsq : Tendsto (fun τ : ℝ => carnotConst X Y * Real.sqrt τ) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun τ : ℝ => Real.sqrt τ) (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0)
    simpa using (h.mono_left nhdsWithin_le_nhds).const_mul (carnotConst X Y)
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with τ hτ
  have hτ0 : 0 < τ := hτ.1
  have hkey := carnot_commutator_step_tangency X Y hτ0.le hτ.2.le
  have heq : τ⁻¹ • (carnotStep X Y τ - 1) - (X * Y - Y * X)
      = τ⁻¹ • (carnotStep X Y τ - 1 - τ • (X * Y - Y * X)) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hτ0.ne', one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ0)]
  calc τ⁻¹ * ‖carnotStep X Y τ - 1 - τ • (X * Y - Y * X)‖
      ≤ τ⁻¹ * (carnotConst X Y * (τ * Real.sqrt τ)) :=
        mul_le_mul_of_nonneg_left hkey (inv_pos.mpr hτ0).le
    _ = carnotConst X Y * Real.sqrt τ := by field_simp

/-- The naive root-free loop `(1 + √τ X)(1 + √τ Y)(1 - √τ X)(1 - √τ Y)`. -/
noncomputable def polyLoop (X Y : 𝔸) (τ : ℝ) : 𝔸 :=
  (1 + Real.sqrt τ • X) * (1 + Real.sqrt τ • Y) * (1 - Real.sqrt τ • X) * (1 - Real.sqrt τ • Y)

/-- On `𝔸 = ℝ` with `X = Y = 1` the naive loop equals `(1 - τ)²`. -/
theorem polyLoop_one_one {τ : ℝ} (hτ : 0 ≤ τ) : polyLoop (1 : ℝ) 1 τ = (1 - τ) ^ 2 := by
  have hss : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ
  simp only [polyLoop, smul_eq_mul, mul_one]
  have : (1 + Real.sqrt τ) * (1 + Real.sqrt τ) * (1 - Real.sqrt τ) * (1 - Real.sqrt τ)
      = (1 - Real.sqrt τ * Real.sqrt τ) ^ 2 := by ring
  rw [this, hss]

/-- **The naive root-free loop does not produce the bracket.** On `𝔸 = ℝ` with `X = Y = 1`
(so `[X, Y] = 0`), `τ⁻¹ (polyLoop 1 1 τ - 1) = τ - 2 → -2 ≠ 0`. -/
theorem polyLoop_naive_not_tangent :
    ¬ Tendsto (fun τ : ℝ => τ⁻¹ • (polyLoop (1 : ℝ) 1 τ - 1)) (𝓝[>] 0)
        (𝓝 ((1 : ℝ) * 1 - 1 * 1)) := by
  intro h
  have h2 : Tendsto (fun τ : ℝ => τ⁻¹ • (polyLoop (1 : ℝ) 1 τ - 1)) (𝓝[>] 0) (𝓝 (-2)) := by
    have hc : Tendsto (fun τ : ℝ => τ - 2) (𝓝[>] 0) (𝓝 (-2)) := by
      have : Tendsto (fun τ : ℝ => τ - 2) (𝓝 0) (𝓝 (0 - 2)) :=
        (continuous_id.sub continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ0 : 0 < τ := hτ
    rw [polyLoop_one_one hτ0.le, smul_eq_mul]
    field_simp
    ring
  have := tendsto_nhds_unique h h2
  norm_num at this

/-! ## Part III. Truncated power-series calculus modulo `τ⁵` -/

/-- Degree-`≤ 4` polynomial in `τ` with coefficients in `𝔸`. -/
noncomputable def tpoly (c : ℕ → 𝔸) (τ : ℝ) : 𝔸 := ∑ j ∈ Finset.range 5, τ ^ j • c j

/-- Cauchy product of coefficient sequences (product in `𝔸[[τ]]`). -/
def tmul (c d : ℕ → 𝔸) (n : ℕ) : 𝔸 := ∑ k ∈ Finset.range (n + 1), c k * d (n - k)

/-- The unit coefficient sequence. -/
def tunit (n : ℕ) : 𝔸 := if n = 0 then 1 else 0

/-- Cauchy powers. -/
def tpow (z : ℕ → 𝔸) : ℕ → ℕ → 𝔸
  | 0 => tunit
  | k + 1 => tmul z (tpow z k)

/-- Coefficients of the degree-4 Taylor polynomial of `e^Z` composed with a series `z`. -/
noncomputable def texp (z : ℕ → 𝔸) (n : ℕ) : 𝔸 :=
  ∑ k ∈ Finset.range 5, ((k.factorial : ℝ)⁻¹) • tpow z k n

/-- `F` agrees with the truncated series `c` up to an error `K τ⁵` on `[0, 1]`. -/
def Approx5 (F : ℝ → 𝔸) (c : ℕ → 𝔸) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ‖F τ - tpoly c τ‖ ≤ K * τ ^ 5

theorem norm_tpoly_le (c : ℕ → 𝔸) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ‖tpoly c τ‖ ≤ ∑ j ∈ Finset.range 5, ‖c j‖ := by
  unfold tpoly
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 j)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1)

theorem approx5_bdd {F : ℝ → 𝔸} {c : ℕ → 𝔸} (h : Approx5 F c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ‖F τ‖ ≤ M := by
  obtain ⟨K, hK, hF⟩ := h
  refine ⟨K + ∑ j ∈ Finset.range 5, ‖c j‖, add_nonneg hK (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    fun τ h0 h1 => ?_⟩
  have h5 : τ ^ 5 ≤ 1 := pow_le_one₀ h0 h1
  calc ‖F τ‖ = ‖(F τ - tpoly c τ) + tpoly c τ‖ := by rw [sub_add_cancel]
    _ ≤ ‖F τ - tpoly c τ‖ + ‖tpoly c τ‖ := norm_add_le _ _
    _ ≤ K * τ ^ 5 + ∑ j ∈ Finset.range 5, ‖c j‖ := add_le_add (hF τ h0 h1) (norm_tpoly_le c h0 h1)
    _ ≤ K + ∑ j ∈ Finset.range 5, ‖c j‖ := by gcongr; exact mul_le_of_le_one_right hK h5

theorem approx5_congr {F : ℝ → 𝔸} {c d : ℕ → 𝔸} (hcd : ∀ j < 5, c j = d j) (h : Approx5 F c) :
    Approx5 F d := by
  have : ∀ τ, tpoly c τ = tpoly d τ := fun τ =>
    Finset.sum_congr rfl fun j hj => by rw [hcd j (Finset.mem_range.mp hj)]
  obtain ⟨K, hK, hF⟩ := h
  exact ⟨K, hK, fun τ h0 h1 => by rw [← this]; exact hF τ h0 h1⟩

theorem approx5_congr_fun {F G : ℝ → 𝔸} {c : ℕ → 𝔸} (hFG : ∀ τ, F τ = G τ) (h : Approx5 G c) :
    Approx5 F c := by
  have : F = G := funext hFG
  rw [this]; exact h

theorem approx5_of_close {F G : ℝ → 𝔸} {c : ℕ → 𝔸} (h : Approx5 G c)
    (hc : ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ‖F τ - G τ‖ ≤ K * τ ^ 5) : Approx5 F c := by
  obtain ⟨K, hK, hG⟩ := h
  obtain ⟨L, hL, hFG⟩ := hc
  refine ⟨L + K, add_nonneg hL hK, fun τ h0 h1 => ?_⟩
  calc ‖F τ - tpoly c τ‖ = ‖(F τ - G τ) + (G τ - tpoly c τ)‖ := by congr 1; abel
    _ ≤ ‖F τ - G τ‖ + ‖G τ - tpoly c τ‖ := norm_add_le _ _
    _ ≤ L * τ ^ 5 + K * τ ^ 5 := add_le_add (hFG τ h0 h1) (hG τ h0 h1)
    _ = (L + K) * τ ^ 5 := by ring

theorem approx5_add {F G : ℝ → 𝔸} {c d : ℕ → 𝔸} (hF : Approx5 F c) (hG : Approx5 G d) :
    Approx5 (fun τ => F τ + G τ) (fun n => c n + d n) := by
  obtain ⟨K, hK, hF⟩ := hF
  obtain ⟨L, hL, hG⟩ := hG
  refine ⟨K + L, add_nonneg hK hL, fun τ h0 h1 => ?_⟩
  have hp : tpoly (fun n => c n + d n) τ = tpoly c τ + tpoly d τ := by
    simp only [tpoly, smul_add, Finset.sum_add_distrib]
  rw [hp]
  calc ‖F τ + G τ - (tpoly c τ + tpoly d τ)‖ = ‖(F τ - tpoly c τ) + (G τ - tpoly d τ)‖ := by
        congr 1; abel
    _ ≤ ‖F τ - tpoly c τ‖ + ‖G τ - tpoly d τ‖ := norm_add_le _ _
    _ ≤ K * τ ^ 5 + L * τ ^ 5 := add_le_add (hF τ h0 h1) (hG τ h0 h1)
    _ = (K + L) * τ ^ 5 := by ring

theorem approx5_smul {F : ℝ → 𝔸} {c : ℕ → 𝔸} (r : ℝ) (hF : Approx5 F c) :
    Approx5 (fun τ => r • F τ) (fun n => r • c n) := by
  obtain ⟨K, hK, hF⟩ := hF
  refine ⟨|r| * K, mul_nonneg (abs_nonneg r) hK, fun τ h0 h1 => ?_⟩
  have hp : tpoly (fun n => r • c n) τ = r • tpoly c τ := by
    simp only [tpoly, Finset.smul_sum, smul_comm r]
  rw [hp, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hF τ h0 h1) (abs_nonneg r)

theorem approx5_zero : Approx5 (fun _ => (0 : 𝔸)) (fun _ => 0) :=
  ⟨0, le_rfl, fun τ _ _ => by simp [tpoly]⟩

theorem approx5_one : Approx5 (fun _ => (1 : 𝔸)) tunit :=
  ⟨0, le_rfl, fun τ _ _ => by simp [tpoly, tunit, Finset.sum_range_succ]⟩

theorem approx5_range_sum (m : ℕ) {F : ℕ → ℝ → 𝔸} {c : ℕ → ℕ → 𝔸}
    (h : ∀ k, Approx5 (F k) (c k)) :
    Approx5 (fun τ => ∑ k ∈ Finset.range m, F k τ) (fun n => ∑ k ∈ Finset.range m, c k n) := by
  induction m with
  | zero => simpa using approx5_zero
  | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact approx5_add ih (h m)

/-- The high-degree part of the product of two truncated polynomials. -/
noncomputable def thigh (c d : ℕ → 𝔸) (τ : ℝ) : 𝔸 :=
  ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
    if 5 ≤ i + j then τ ^ (i + j - 5) • (c i * d j) else 0

theorem tpoly_mul_tpoly (c d : ℕ → 𝔸) (τ : ℝ) :
    tpoly c τ * tpoly d τ = tpoly (tmul c d) τ + τ ^ 5 • thigh c d τ := by
  simp only [tpoly, tmul, thigh, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    add_mul, mul_add, smul_mul_smul_comm, Finset.smul_sum, smul_add]
  norm_num
  module

theorem norm_thigh_le (c d : ℕ → 𝔸) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ‖thigh c d τ‖ ≤ ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, ‖c i‖ * ‖d j‖ := by
  unfold thigh
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1)).trans (norm_mul_le _ _)
  · rw [norm_zero]; positivity

theorem approx5_mul {F G : ℝ → 𝔸} {c d : ℕ → 𝔸} (hF : Approx5 F c) (hG : Approx5 G d) :
    Approx5 (fun τ => F τ * G τ) (tmul c d) := by
  obtain ⟨M, hM, hGb⟩ := approx5_bdd hG
  obtain ⟨K, hK, hF⟩ := hF
  obtain ⟨L, hL, hG⟩ := hG
  set S := ∑ j ∈ Finset.range 5, ‖c j‖
  set H := ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, ‖c i‖ * ‖d j‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨K * M + S * L + H, by positivity, fun τ h0 h1 => ?_⟩
  have hid : F τ * G τ - tpoly (tmul c d) τ
      = (F τ - tpoly c τ) * G τ + tpoly c τ * (G τ - tpoly d τ) + τ ^ 5 • thigh c d τ := by
    have := tpoly_mul_tpoly c d τ
    rw [eq_sub_of_add_eq this.symm]
    noncomm_ring
  have h5 : 0 ≤ τ ^ 5 := pow_nonneg h0 5
  rw [hid]
  calc ‖(F τ - tpoly c τ) * G τ + tpoly c τ * (G τ - tpoly d τ) + τ ^ 5 • thigh c d τ‖
      ≤ ‖F τ - tpoly c τ‖ * ‖G τ‖ + ‖tpoly c τ‖ * ‖G τ - tpoly d τ‖ + τ ^ 5 * ‖thigh c d τ‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h5]
    _ ≤ (K * τ ^ 5) * M + S * (L * τ ^ 5) + τ ^ 5 * H := by
        gcongr
        · exact hF τ h0 h1
        · exact hGb τ h0 h1
        · exact norm_tpoly_le c h0 h1
        · exact hG τ h0 h1
        · exact norm_thigh_le c d h0 h1
    _ = (K * M + S * L + H) * τ ^ 5 := by ring

theorem approx5_pow {Z : ℝ → 𝔸} {z : ℕ → 𝔸} (hZ : Approx5 Z z) (k : ℕ) :
    Approx5 (fun τ => Z τ ^ k) (tpow z k) := by
  induction k with
  | zero => simpa [tpow] using approx5_one
  | succ k ih =>
      simp only [pow_succ', tpow]
      exact approx5_mul hZ ih

/-- **Exponential of a series vanishing at `τ = 0`.** -/
theorem approx5_exp {Z : ℝ → 𝔸} {z : ℕ → 𝔸} (hZ : Approx5 Z z)
    (hlin : ∃ L : ℝ, 0 ≤ L ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ‖Z τ‖ ≤ L * τ) :
    Approx5 (fun τ => NormedSpace.exp (Z τ)) (texp z) := by
  have hP : Approx5 (fun τ => ∑ k ∈ Finset.range 5, ((k.factorial : ℝ)⁻¹) • Z τ ^ k) (texp z) :=
    approx5_range_sum 5 fun k => approx5_smul _ (approx5_pow hZ k)
  refine approx5_of_close hP ?_
  obtain ⟨L, hL, hZL⟩ := hlin
  refine ⟨L ^ 5 * Real.exp L, by positivity, fun τ h0 h1 => ?_⟩
  have hz : ‖Z τ‖ ≤ L * τ := hZL τ h0 h1
  have hzL : ‖Z τ‖ ≤ L := hz.trans (mul_le_of_le_one_right hL h1)
  calc ‖NormedSpace.exp (Z τ) - ∑ k ∈ Finset.range 5, ((k.factorial : ℝ)⁻¹) • Z τ ^ k‖
      ≤ ‖Z τ‖ ^ 5 * Real.exp ‖Z τ‖ := exp_sub_partialSum_le (Z τ) 5 (by norm_num)
    _ ≤ (L * τ) ^ 5 * Real.exp L := by
        gcongr
    _ = L ^ 5 * Real.exp L * τ ^ 5 := by ring

/-- The coefficient sequence of `τ u + τ³ w`. -/
def lin (u w : 𝔸) : ℕ → 𝔸
  | 1 => u
  | 3 => w
  | _ => 0

/-- Explicit Taylor coefficients of `e^{τ u + τ³ w}` through order `τ⁴`. -/
noncomputable def ex (u w : 𝔸) : ℕ → 𝔸
  | 0 => 1
  | 1 => u
  | 2 => (1 / 2 : ℝ) • (u * u)
  | 3 => (1 / 6 : ℝ) • (u * u * u) + w
  | 4 => (1 / 24 : ℝ) • (u * u * u * u) + (1 / 2 : ℝ) • (u * w + w * u)
  | _ => 0

theorem texp_lin (u w : 𝔸) : ∀ j < 5, texp (lin u w) j = ex u w j := by
  intro j hj
  interval_cases j <;>
  simp [texp, tpow, tmul, tunit, lin, ex, Finset.sum_range_succ, Nat.factorial, mul_assoc] <;>
  module

/-- **Taylor expansion of `e^{τ u + τ³ w}` modulo `τ⁵`.** -/
theorem approx5_exp_lin (u w : 𝔸) :
    Approx5 (fun τ => NormedSpace.exp (τ • u + τ ^ 3 • w)) (ex u w) := by
  have hZ : Approx5 (fun τ : ℝ => τ • u + τ ^ 3 • w) (lin u w) :=
    ⟨0, le_rfl, fun τ _ _ => by simp [tpoly, lin, Finset.sum_range_succ]⟩
  refine approx5_congr (texp_lin u w) (approx5_exp hZ ⟨‖u‖ + ‖w‖, by positivity, fun τ h0 h1 => ?_⟩)
  have h3 : τ ^ 3 ≤ τ := by
    calc τ ^ 3 = τ * τ ^ 2 := by ring
      _ ≤ τ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) h0
      _ = τ := mul_one τ
  calc ‖τ • u + τ ^ 3 • w‖ ≤ ‖τ • u‖ + ‖τ ^ 3 • w‖ := norm_add_le _ _
    _ = τ * ‖u‖ + τ ^ 3 * ‖w‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
          abs_of_nonneg (pow_nonneg h0 3)]
    _ ≤ τ * ‖u‖ + τ * ‖w‖ := by gcongr
    _ = (‖u‖ + ‖w‖) * τ := by ring

/-! ## Part IV. Chin's positive fourth-order splitting -/

/-- The double commutator `[V, [T, V]]`. -/
def dcomm (T V : 𝔸) : 𝔸 := V * (T * V - V * T) - (T * V - V * T) * V

/-- Chin's scheme with strictly positive weights `1/6, 1/2, 2/3, 1/2, 1/6`:
`e^{(τ/6)V} e^{(τ/2)T} e^{(2τ/3)(V + (τ²/48)[V,[T,V]])} e^{(τ/2)T} e^{(τ/6)V}`. -/
noncomputable def chinStep (T V : 𝔸) (τ : ℝ) : 𝔸 :=
  NormedSpace.exp ((τ / 6) • V) * NormedSpace.exp ((τ / 2) • T) *
    NormedSpace.exp ((2 * τ / 3) • (V + (τ ^ 2 / 48) • dcomm T V)) *
    NormedSpace.exp ((τ / 2) • T) * NormedSpace.exp ((τ / 6) • V)

/-- Chin's scheme with the middle exponential split as `e^{(2τ/3)V} e^{(τ³/72)[V,[T,V]]}`. -/
noncomputable def chinStepSplit (T V : 𝔸) (τ : ℝ) : 𝔸 :=
  NormedSpace.exp ((τ / 6) • V) * NormedSpace.exp ((τ / 2) • T) *
    NormedSpace.exp ((2 * τ / 3) • V) * NormedSpace.exp ((τ ^ 3 / 72) • dcomm T V) *
    NormedSpace.exp ((τ / 2) • T) * NormedSpace.exp ((τ / 6) • V)

/-- All five step weights of Chin's scheme are strictly positive and consistent. -/
theorem chin_weights_pos :
    (0 : ℝ) < 1 / 6 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 2 / 3 ∧
      (1 / 6 + 2 / 3 + 1 / 6 : ℝ) = 1 ∧ (1 / 2 + 1 / 2 : ℝ) = 1 := by
  norm_num

/-- The truncated series of Chin's step. -/
noncomputable def chinCoef (T V : 𝔸) : ℕ → 𝔸 :=
  tmul (tmul (tmul (tmul (ex ((1 / 6 : ℝ) • V) 0) (ex ((1 / 2 : ℝ) • T) 0))
    (ex ((2 / 3 : ℝ) • V) ((1 / 72 : ℝ) • dcomm T V))) (ex ((1 / 2 : ℝ) • T) 0))
    (ex ((1 / 6 : ℝ) • V) 0)

/-- **Exact noncommutative vanishing of the orders `τ⁰ … τ⁴`** for arbitrary `T, V`:
the Taylor coefficients of Chin's step coincide with those of `e^{τ(T+V)}` through `τ⁴`. -/
theorem chin_coefficients_eq (T V : 𝔸) : ∀ j < 5, chinCoef T V j = ex (T + V) 0 j := by
  intro j hj
  interval_cases j <;>
  simp [chinCoef, tmul, ex, dcomm, Finset.sum_range_succ, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, mul_assoc] <;>
  module

/-- `e^{(c τ) • X}` in the normal form `e^{τ u + τ³ w}`. -/
theorem approx5_exp_scaled (r : ℝ) (X : 𝔸) :
    Approx5 (fun τ => NormedSpace.exp ((τ * r) • X)) (ex (r • X) 0) :=
  approx5_congr_fun (fun τ => by rw [smul_zero, add_zero, smul_smul])
    (approx5_exp_lin (r • X) 0)

/-- Chin's step agrees with its truncated series modulo `τ⁵`. -/
theorem approx5_chinStep (T V : 𝔸) : Approx5 (chinStep T V) (chinCoef T V) := by
  have hm : Approx5 (fun τ => NormedSpace.exp ((2 * τ / 3) • (V + (τ ^ 2 / 48) • dcomm T V)))
      (ex ((2 / 3 : ℝ) • V) ((1 / 72 : ℝ) • dcomm T V)) := by
    refine approx5_congr_fun (fun τ => ?_) (approx5_exp_lin ((2 / 3 : ℝ) • V) ((1 / 72 : ℝ) • dcomm T V))
    congr 1
    simp only [smul_add, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have ha : Approx5 (fun τ : ℝ => NormedSpace.exp ((τ / 6) • V)) (ex ((1 / 6 : ℝ) • V) 0) :=
    approx5_congr_fun (fun τ => by rw [div_eq_mul_one_div τ 6]) (approx5_exp_scaled _ V)
  have hb : Approx5 (fun τ : ℝ => NormedSpace.exp ((τ / 2) • T)) (ex ((1 / 2 : ℝ) • T) 0) :=
    approx5_congr_fun (fun τ => by rw [div_eq_mul_one_div τ 2]) (approx5_exp_scaled _ T)
  exact approx5_mul (approx5_mul (approx5_mul (approx5_mul ha hb) hm) hb) ha

/-- **Chin's positive fourth-order splitting** (`chin_positive_fourth_order_splitting`).
For arbitrary `T, V` in a Banach algebra, the strictly positive-weight scheme
`e^{(τ/6)V} e^{(τ/2)T} e^{(2τ/3)V_eff(τ)} e^{(τ/2)T} e^{(τ/6)V}`,
`V_eff(τ) = V + (τ²/48)[V,[T,V]]`, satisfies `‖S_Chin(τ) - e^{τ(T+V)}‖ ≤ C τ⁵` on `[0, 1]`. -/
theorem chin_positive_fourth_order_splitting (T V : 𝔸) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      ‖chinStep T V τ - NormedSpace.exp (τ • (T + V))‖ ≤ C * τ ^ 5 := by
  obtain ⟨K, hK, hc⟩ := approx5_congr (chin_coefficients_eq T V) (approx5_chinStep T V)
  obtain ⟨L, hL, he⟩ := approx5_congr_fun (fun τ => by rw [smul_zero, add_zero])
    (approx5_exp_lin (T + V) 0)
  refine ⟨K + L, add_nonneg hK hL, fun τ h0 h1 => ?_⟩
  calc ‖chinStep T V τ - NormedSpace.exp (τ • (T + V))‖
      = ‖(chinStep T V τ - tpoly (ex (T + V) 0) τ)
          - (NormedSpace.exp (τ • (T + V)) - tpoly (ex (T + V) 0) τ)‖ := by congr 1; abel
    _ ≤ ‖chinStep T V τ - tpoly (ex (T + V) 0) τ‖
          + ‖NormedSpace.exp (τ • (T + V)) - tpoly (ex (T + V) 0) τ‖ := norm_sub_le _ _
    _ ≤ K * τ ^ 5 + L * τ ^ 5 := add_le_add (hc τ h0 h1) (he τ h0 h1)
    _ = (K + L) * τ ^ 5 := by ring

/-- Under the closure hypothesis `[V, [V, [T, V]]] = 0` the middle exponential splits. -/
theorem chinStepSplit_eq (T V : 𝔸) (hVD : V * dcomm T V = dcomm T V * V) (τ : ℝ) :
    chinStepSplit T V τ = chinStep T V τ := by
  have hr : ∀ w : 𝔸, w ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℝ 𝔸).radius := fun w => by
    rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
  have hc : Commute V (dcomm T V) := hVD
  have hcomm : Commute ((2 * τ / 3) • V) ((τ ^ 3 / 72) • dcomm T V) :=
    (hc.smul_left _).smul_right _
  have hsplit : NormedSpace.exp ((2 * τ / 3) • (V + (τ ^ 2 / 48) • dcomm T V))
      = NormedSpace.exp ((2 * τ / 3) • V) * NormedSpace.exp ((τ ^ 3 / 72) • dcomm T V) := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball hcomm (hr _) (hr _)]
    congr 1
    rw [smul_add, smul_smul]
    congr 2; ring
  simp only [chinStep, chinStepSplit, hsplit, mul_assoc]

/-- **Split Chin scheme, fourth order**: with `[V,[V,[T,V]]] = 0` (e.g. `T = -Δ`, `V = V(x)`,
where `[V,[T,V]] = 2|∇V|²` is a multiplication operator), the six-exponential positive scheme
has defect `O(τ⁵)`. -/
theorem chin_split_fourth_order (T V : 𝔸) (hVD : V * dcomm T V = dcomm T V * V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      ‖chinStepSplit T V τ - NormedSpace.exp (τ • (T + V))‖ ≤ C * τ ^ 5 := by
  obtain ⟨C, hC, h⟩ := chin_positive_fourth_order_splitting T V
  exact ⟨C, hC, fun τ h0 h1 => by rw [chinStepSplit_eq T V hVD]; exact h τ h0 h1⟩

end ChernoffProductNotes.CarnotChin

/-! ## A non-degenerate operator instance -/

namespace ChernoffProductNotes.CarnotChin.Instance

open ChernoffProductNotes.CarnotChin
open Matrix
open scoped Matrix.Norms.Operator

/-- `V = E₁₂`. -/
def Vm : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- `T = E₂₁`. -/
def Tm : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem commutator_Tm_Vm : Tm * Vm - Vm * Tm = !![-1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Tm, Vm, Matrix.mul_apply, Fin.sum_univ_two]

/-- `[T, V] ≠ 0`. -/
theorem commutator_Tm_Vm_ne_zero : Tm * Vm - Vm * Tm ≠ 0 := by
  rw [commutator_Tm_Vm]
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- `[V, [T, V]] = 2 V ≠ 0`. -/
theorem dcomm_Tm_Vm : dcomm Tm Vm = (2 : ℝ) • Vm := by
  unfold dcomm
  ext i j; fin_cases i <;> fin_cases j <;> simp [Tm, Vm] <;> norm_num

theorem dcomm_Tm_Vm_ne_zero : dcomm Tm Vm ≠ 0 := by
  rw [dcomm_Tm_Vm]
  intro h
  have := congrFun (congrFun h 0) 1
  simp [Vm] at this

/-- `[V, [V, [T, V]]] = 0`. -/
theorem Vm_comm_dcomm : Vm * dcomm Tm Vm = dcomm Tm Vm * Vm := by
  rw [dcomm_Tm_Vm, mul_smul_comm, smul_mul_assoc]


/-- **Non-degenerate instance**: for `T = E₂₁`, `V = E₁₂` (so `[T, V] ≠ 0`,
`[V, [T, V]] = 2V ≠ 0`, `[V, [V, [T, V]]] = 0`) the split positive Chin scheme has defect `O(τ⁵)`. -/
theorem chin_nondegenerate_instance :
    Tm * Vm - Vm * Tm ≠ 0 ∧ dcomm Tm Vm ≠ 0 ∧ Vm * dcomm Tm Vm = dcomm Tm Vm * Vm ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
        ‖chinStepSplit Tm Vm τ - NormedSpace.exp (τ • (Tm + Vm))‖ ≤ C * τ ^ 5 :=
  ⟨commutator_Tm_Vm_ne_zero, dcomm_Tm_Vm_ne_zero, Vm_comm_dcomm,
    chin_split_fourth_order Tm Vm Vm_comm_dcomm⟩

end ChernoffProductNotes.CarnotChin.Instance

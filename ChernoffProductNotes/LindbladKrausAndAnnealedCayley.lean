import Mathlib

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# Kraus–Cayley CPTP channels for GKSL generators on `𝓗 →L[ℂ] 𝓗`

`𝓗` is an arbitrary (in general infinite-dimensional) complex Hilbert space.

* **Part I (rational Kraus channel).** For a self-adjoint `Heff`, jump operators `L_μ`,
  `Γ = ∑ L_μ* L_μ` and `X = (τ/2)Γ + iτ Heff`, the operator `1 + X` is coercive,
  `re⟪(1+X)x, x⟫ = ‖x‖² + (τ/2)∑‖L_μ x‖²`, hence (Lax–Milgram) invertible for **every** `τ ≥ 0`
  with `‖(1+X)⁻¹‖ ≤ 1` (`resolvent_exists`). The Kraus operators `K₀ = (1 − X)(1 + X)⁻¹`,
  `K_μ = √(2τ) L_μ(1 + X)⁻¹` satisfy `K₀*K₀ + ∑ K_μ*K_μ = 1` and preserve positivity, and the
  channel has local defect `‖Φ_τ(ρ) − ρ − 2τ𝓛ρ‖ ≤ (8a² + 4aℓ)τ²‖ρ‖` with respect to the GKSL
  generator `𝓛ρ = −i[H, ρ] + ∑ L ρ L* − ½{Γ, ρ}` (`rationalChannel_defect`).
* **Part II (annealed Cayley channel).** For self-adjoint `G` with `‖G‖ < 1`, the Cayley transform
  `(1 − iG)(1 + iG)⁻¹` is unitary; the Rademacher average
  `Φ_τ ρ = ½(U₊ρU₊* + U₋ρU₋*)`, `U_± = cayley(τH ± √τ V)`, is unital, Kraus-complete and positive,
  with `‖Φ_τ ρ − ρ − 2τ 𝓛ρ‖ = O(τ^{3/2})`, improved to `O(τ²)` when `H = 0` by exact cancellation of
  odd orders.
* **Part III (τ-quantization).** In any `ℂ`-algebra with `[P, M_a] = −iħ M_{a'}`, the
  τ-ordered quantization of `a(x)p²` equals `P M_a P + (2τ − 1)(−iħ) M_{a'} P − τ²ħ² M_{a''}`;
  for the Weyl order `τ = 1/2` the potential correction is `−(ħ²/4) M_{a''}`.

References: G. Lindblad, Comm. Math. Phys. 48 (1976); V. Gorini, A. Kossakowski,
E. C. G. Sudarshan, J. Math. Phys. 17 (1976); P. D. Lax, A. N. Milgram, Ann. Math. Stud. 33 (1954);
F. A. Berezin, M. A. Shubin, The Schrödinger Equation (1991).
-/

namespace ChernoffProductNotes.LindbladCayley

/-! ## Part I. The rational Kraus channel

### General Kraus completeness in any unital `*`-ring -/

/-- **Kraus completeness from a one-sided resolvent.** In any unital `*`-ring, if `Res` right-inverts
`A` and the dissipator closes the gap `star B * B + Diss = star A * A`, the Kraus family
`K₀ = B * Res` plus the `Res`-conjugated dissipator sums to `1`. Purely algebraic CPTP core, with no
finite-dimensionality. -/
theorem kraus_completeness_of_resolvent {R : Type*} [Ring R] [StarRing R]
    (A B Res Diss : R) (hinv : A * Res = 1)
    (hrel : star B * B + Diss = star A * A) :
    star (B * Res) * (B * Res) + star Res * Diss * Res = 1 := by
  have e1 : star (B * Res) * (B * Res) = star Res * (star B * B) * Res := by
    rw [star_mul]; noncomm_ring
  rw [e1]
  have e2 : star Res * (star B * B) * Res + star Res * Diss * Res
      = star Res * (star B * B + Diss) * Res := by noncomm_ring
  rw [e2, hrel]
  have e3 : star Res * (star A * A) * Res = star (A * Res) * (A * Res) := by
    rw [star_mul]; noncomm_ring
  rw [e3, hinv, star_one, mul_one]

/-! ### The GKSL channel on the infinite-dimensional Hilbert space `H →L[ℂ] H` -/

section Lindblad

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
variable (τ : ℝ) {m : ℕ} (Heff : 𝓗 →L[ℂ] 𝓗) (L : Fin m → (𝓗 →L[ℂ] 𝓗))

/-- GKSL dissipator `Γ = ∑ μ, L_μ* L_μ`. -/
noncomputable def dissipator : 𝓗 →L[ℂ] 𝓗 := ∑ μ, star (L μ) * (L μ)

/-- Rational drift `X = (τ/2)•Γ + (iτ)•Heff`. -/
noncomputable def drift : 𝓗 →L[ℂ] 𝓗 :=
  ((τ / 2 : ℝ) : ℂ) • dissipator L + (Complex.I * (τ : ℂ)) • Heff

theorem dissipator_isSelfAdjoint : star (dissipator L) = dissipator L := by
  unfold dissipator
  rw [star_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [star_mul, star_star]

theorem dissipator_isPositive : (dissipator L).IsPositive := by
  unfold dissipator
  refine ContinuousLinearMap.isPositive_sum _ (fun μ _ => ?_)
  have := ContinuousLinearMap.isPositive_adjoint_comp_self (L μ)
  simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using this

/-- `X + X* = τ•Γ`. -/
theorem drift_add_star (hH : star Heff = Heff) :
    drift τ Heff L + star (drift τ Heff L) = ((τ : ℝ) : ℂ) • dissipator L := by
  unfold drift
  rw [star_add, star_smul, star_smul, dissipator_isSelfAdjoint, hH]
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  module

/-- The resolvent argument `A = 1 + X`. -/
noncomputable def resolventArg : 𝓗 →L[ℂ] 𝓗 := 1 + drift τ Heff L

/-- Kraus operator `K₀ = (1 - X) * Res`. -/
noncomputable def kraus0 (Res : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 := (1 - drift τ Heff L) * Res

/-- Kraus operators `K μ = √(2τ) • (L μ * Res)`. -/
noncomputable def krausJump (Res : 𝓗 →L[ℂ] 𝓗) (μ : Fin m) : 𝓗 →L[ℂ] 𝓗 :=
  ((Real.sqrt (2 * τ) : ℝ) : ℂ) • (L μ * Res)

/-- The dissipator Kraus contribution equals `Res* (2τ•Γ) Res`. -/
theorem sum_star_krausJump (hτ : 0 ≤ τ) (Res : 𝓗 →L[ℂ] 𝓗) :
    (∑ μ, star (krausJump τ L Res μ) * (krausJump τ L Res μ))
      = star Res * (((2 * τ : ℝ) : ℂ) • dissipator L) * Res := by
  have hc : ((Real.sqrt (2 * τ) : ℝ) : ℂ) * ((Real.sqrt (2 * τ) : ℝ) : ℂ)
      = ((2 * τ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 2 * τ)]
  have hterm : ∀ μ : Fin m, star (krausJump τ L Res μ) * (krausJump τ L Res μ)
      = ((2 * τ : ℝ) : ℂ) • (star Res * (star (L μ) * (L μ)) * Res) := by
    intro μ
    unfold krausJump
    rw [star_smul, star_mul,
      show star ((Real.sqrt (2*τ):ℝ):ℂ) = ((Real.sqrt (2*τ):ℝ):ℂ) from by
        rw [Complex.star_def, Complex.conj_ofReal],
      smul_mul_smul_comm, hc]
    congr 1
  rw [Finset.sum_congr rfl (fun μ _ => hterm μ), ← Finset.smul_sum,
    mul_smul_comm, smul_mul_assoc]
  congr 1
  unfold dissipator
  rw [Finset.mul_sum, Finset.sum_mul]

/-- **Infinite-dimensional Kraus completeness (CPTP trace preservation).** Given a right
resolvent `Res` of `A = 1 + X`, the GKSL Kraus family satisfies
`K₀* K₀ + ∑ μ, K_μ* K_μ = 1` exactly in `H →L[ℂ] H`. -/
theorem lindblad_kraus_completeness (hτ : 0 ≤ τ) (hH : star Heff = Heff)
    (Res : 𝓗 →L[ℂ] 𝓗) (hinv : resolventArg τ Heff L * Res = 1) :
    star (kraus0 τ Heff L Res) * (kraus0 τ Heff L Res)
      + ∑ μ, star (krausJump τ L Res μ) * (krausJump τ L Res μ) = 1 := by
  rw [sum_star_krausJump τ L hτ Res]
  unfold kraus0
  refine kraus_completeness_of_resolvent (resolventArg τ Heff L) (1 - drift τ Heff L) Res
    (((2 * τ : ℝ) : ℂ) • dissipator L) hinv ?_
  -- hrel : star (1 - X) * (1 - X) + 2τ•Γ = star A * A
  unfold resolventArg
  have hstarA : star (1 + drift τ Heff L) = 1 + star (drift τ Heff L) := by
    rw [star_add, star_one]
  have hstarB : star (1 - drift τ Heff L) = 1 - star (drift τ Heff L) := by
    rw [star_sub, star_one]
  rw [hstarA, hstarB]
  have hDiss : ((2 * τ : ℝ) : ℂ) • dissipator L
      = (drift τ Heff L + star (drift τ Heff L)) + (drift τ Heff L + star (drift τ Heff L)) := by
    rw [drift_add_star τ Heff L hH, ← add_smul]
    congr 1; push_cast; ring
  rw [hDiss]; noncomm_ring

/-! ### Lax–Milgram coercivity and resolvent existence -/

/-- **Lax–Milgram coercivity identity.** `re ⟪(1+X) x, x⟫ = ‖x‖² + (τ/2) ∑ μ, ‖L μ x‖²`. -/
theorem coercive_identity (hH : star Heff = Heff) (x : 𝓗) :
    RCLike.re (inner ℂ ((resolventArg τ Heff L) x) x)
      = ‖x‖ ^ 2 + (τ / 2) * ∑ μ, ‖L μ x‖ ^ 2 := by
  have hGamma : inner ℂ ((dissipator L) x) x = ((∑ μ, ‖L μ x‖ ^ 2 : ℝ) : ℂ) := by
    unfold dissipator
    rw [ContinuousLinearMap.sum_apply, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsa : IsSelfAdjoint Heff := hH
  have hsymm : inner ℂ (Heff x) x = inner ℂ x (Heff x) :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) x x
  have hHreal : inner ℂ (Heff x) x = ((RCLike.re (inner ℂ (Heff x) x) : ℝ) : ℂ) := by
    refine (RCLike.conj_eq_iff_re.mp ?_).symm
    rw [inner_conj_symm, ← hsymm]
  unfold resolventArg drift
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, inner_add_left, inner_add_left,
    inner_smul_left, inner_smul_left, hGamma, hHreal, inner_self_eq_norm_sq_to_K,
    Complex.conj_ofReal,
    show (starRingEnd ℂ) (Complex.I * (τ:ℂ)) = -(Complex.I * (τ:ℂ)) from by
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring]
  simp only [map_add]
  rw [RCLike.re_ofReal_pow, RCLike.re_eq_complex_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, mul_zero, zero_mul, sub_zero, neg_zero, add_zero]

/-- **Coercive lower bound.** `‖x‖ ≤ ‖(1+X) x‖` for `τ ≥ 0` (injectivity of the resolvent arg). -/
theorem coercive_bounded_below (hτ : 0 ≤ τ) (hH : star Heff = Heff) (x : 𝓗) :
    ‖x‖ ≤ ‖(resolventArg τ Heff L) x‖ := by
  have hpos : 0 ≤ (τ / 2) * ∑ μ, ‖L μ x‖ ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun μ _ => sq_nonneg _)
  have hge : ‖x‖ ^ 2 ≤ RCLike.re (inner ℂ ((resolventArg τ Heff L) x) x) := by
    rw [coercive_identity τ Heff L hH x]; linarith
  have hcs : RCLike.re (inner ℂ ((resolventArg τ Heff L) x) x)
      ≤ ‖(resolventArg τ Heff L) x‖ * ‖x‖ := by
    calc RCLike.re (inner ℂ ((resolventArg τ Heff L) x) x)
        ≤ ‖inner ℂ ((resolventArg τ Heff L) x) x‖ := RCLike.re_le_norm _
      _ ≤ ‖(resolventArg τ Heff L) x‖ * ‖x‖ := norm_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · rw [← hx]; exact norm_nonneg _
  · have : ‖x‖ * ‖x‖ ≤ ‖(resolventArg τ Heff L) x‖ * ‖x‖ := by
      rw [← sq]; exact le_trans hge hcs
    exact le_of_mul_le_mul_right this hx

/-- **Resolvent existence via Neumann series.** When `‖X‖ < 1`, `A = 1 + X` is a unit,
producing a two-sided inverse `Res` with `A * Res = 1` and `Res * A = 1`. Non-vacuous: pick
`τ`, `Heff`, `L` small. -/
theorem resolvent_exists_of_norm_lt (hX : ‖drift τ Heff L‖ < 1) :
    ∃ Res : 𝓗 →L[ℂ] 𝓗, resolventArg τ Heff L * Res = 1 ∧ Res * resolventArg τ Heff L = 1 := by
  have hu : IsUnit (resolventArg τ Heff L) := by
    unfold resolventArg
    rw [← sub_neg_eq_add]
    exact isUnit_one_sub_of_norm_lt_one (by rwa [norm_neg])
  obtain ⟨u, hu⟩ := hu
  exact ⟨↑u⁻¹, by rw [← hu]; exact u.mul_inv, by rw [← hu]; exact u.inv_mul⟩

/-! ### Positivity preservation (positivity; complete positivity follows from the Kraus form, not formalized) -/

/-- **Positivity preservation.** For any positive state `ρ`, the channel output
`K₀ ρ K₀* + ∑ μ, K_μ ρ K_μ*` is positive. -/
theorem lindblad_positivity_preserving (Res : 𝓗 →L[ℂ] 𝓗)
    {ρ : 𝓗 →L[ℂ] 𝓗} (hρ : ρ.IsPositive) :
    (kraus0 τ Heff L Res * ρ * star (kraus0 τ Heff L Res)
      + ∑ μ, krausJump τ L Res μ * ρ * star (krausJump τ L Res μ)).IsPositive := by
  refine ContinuousLinearMap.IsPositive.add ?_ ?_
  · have := hρ.conj_adjoint (kraus0 τ Heff L Res)
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.comp_assoc] using this
  · refine ContinuousLinearMap.isPositive_sum _ (fun μ _ => ?_)
    have := hρ.conj_adjoint (krausJump τ L Res μ)
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.comp_assoc] using this


/-! ### Lax–Milgram: the resolvent exists for every `τ ≥ 0` -/

/-- `1 + X` is bijective for every `τ ≥ 0`: it is bounded below (coercivity), so its range is
closed, and the orthogonal complement of the range is trivial (again by coercivity). -/
theorem resolventArg_bijective (hτ : 0 ≤ τ) (hH : star Heff = Heff) :
    Function.Bijective (resolventArg τ Heff L) := by
  set A := resolventArg τ Heff L with hA
  have hbelow := coercive_bounded_below τ Heff L hτ hH
  have hinj : Function.Injective A := by
    intro x y hxy
    have := hbelow (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  refine ⟨hinj, ?_⟩
  have hanti : AntilipschitzWith 1 A := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa using hbelow (x - y)
  have hclosed : IsClosed (Set.range A) := hanti.isClosed_range A.uniformContinuous
  set K : Submodule ℂ 𝓗 := LinearMap.range (A : 𝓗 →ₗ[ℂ] 𝓗) with hK
  have hKset : (K : Set 𝓗) = Set.range A := by
    rw [hK, LinearMap.coe_range]; rfl
  have hperp : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h0 : inner ℂ (A y) y = 0 :=
      (Submodule.mem_orthogonal K y).1 hy (A y) ⟨y, rfl⟩
    have hre := coercive_identity τ Heff L hH y
    rw [← hA, h0, map_zero] at hre
    have hs : 0 ≤ (τ / 2) * ∑ μ, ‖L μ y‖ ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun μ _ => sq_nonneg _)
    have : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y‖]
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  have htop : K.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hperp, Submodule.bot_orthogonal_eq_top]
  have hKc : IsClosed (K : Set 𝓗) := by rw [hKset]; exact hclosed
  rw [hKc.submodule_topologicalClosure_eq] at htop
  intro y
  have hy : y ∈ K := by rw [htop]; trivial
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, hx⟩

/-- **Unconditional resolvent.** For every `τ ≥ 0` there is a two-sided inverse `Res` of `1 + X`
with `‖Res‖ ≤ 1`; no smallness of `τ`, `Heff` or `L` is needed. -/
theorem resolvent_exists (hτ : 0 ≤ τ) (hH : star Heff = Heff) :
    ∃ Res : 𝓗 →L[ℂ] 𝓗, resolventArg τ Heff L * Res = 1 ∧ Res * resolventArg τ Heff L = 1 ∧
      ‖Res‖ ≤ 1 := by
  have hb := resolventArg_bijective τ Heff L hτ hH
  set e := ContinuousLinearEquiv.ofBijective (resolventArg τ Heff L)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2) with he
  refine ⟨e.symm.toContinuousLinearMap, ?_, ?_, ?_⟩
  · ext x
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.one_apply]
    exact ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ x
  · ext x
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.one_apply]
    exact ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ x
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    have h := coercive_bounded_below τ Heff L hτ hH (e.symm y)
    have : resolventArg τ Heff L (e.symm y) = y :=
      ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ y
    rw [this] at h
    simpa using h

/-- **The rational GKSL channel is CPTP for every `τ ≥ 0`.** -/
theorem lindblad_channel_exists (hτ : 0 ≤ τ) (hH : star Heff = Heff) :
    ∃ Res : 𝓗 →L[ℂ] 𝓗, ‖Res‖ ≤ 1 ∧
      star (kraus0 τ Heff L Res) * (kraus0 τ Heff L Res)
        + ∑ μ, star (krausJump τ L Res μ) * (krausJump τ L Res μ) = 1 := by
  obtain ⟨Res, h1, _, h3⟩ := resolvent_exists τ Heff L hτ hH
  exact ⟨Res, h3, lindblad_kraus_completeness τ Heff L hτ hH Res h1⟩

/-! ### Local `O(τ²)` defect of the rational CPTP channel -/

/-- The GKSL generator `𝓛ρ = −i[H, ρ] + ∑ L ρ L* − ½{Γ, ρ}`. -/
noncomputable def gkslGen (ρ : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  (-Complex.I) • (Heff * ρ - ρ * Heff) + ∑ μ, L μ * ρ * star (L μ)
    - (1 / 2 : ℂ) • (dissipator L * ρ + ρ * dissipator L)

/-- The rational Kraus channel `Φ(ρ) = K₀ ρ K₀* + ∑ K_μ ρ K_μ*`. -/
noncomputable def rationalChannel (Res ρ : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  kraus0 τ Heff L Res * ρ * star (kraus0 τ Heff L Res)
    + ∑ μ, krausJump τ L Res μ * ρ * star (krausJump τ L Res μ)

theorem star_drift (hH : star Heff = Heff) :
    star (drift τ Heff L)
      = ((τ / 2 : ℝ) : ℂ) • dissipator L - (Complex.I * (τ : ℂ)) • Heff := by
  unfold drift
  rw [star_add, star_smul, star_smul, dissipator_isSelfAdjoint, hH]
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
  module

theorem norm_drift_le (hτ : 0 ≤ τ) :
    ‖drift τ Heff L‖ ≤ τ * (‖dissipator L‖ / 2 + ‖Heff‖) := by
  unfold drift
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ τ / 2),
    abs_of_nonneg hτ]
  ring_nf
  rfl

/-- `2τ 𝓛ρ = −2(Xρ + ρX*) + 2τ ∑ L ρ L*`. -/
theorem two_tau_gkslGen (hH : star Heff = Heff) (ρ : 𝓗 →L[ℂ] 𝓗) :
    ((2 * τ : ℝ) : ℂ) • gkslGen Heff L ρ
      = -(2 : ℂ) • (drift τ Heff L * ρ + ρ * star (drift τ Heff L))
        + ((2 * τ : ℝ) : ℂ) • ∑ μ, L μ * ρ * star (L μ) := by
  rw [star_drift τ Heff L hH]
  unfold gkslGen drift
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul]
  push_cast
  module

/-- **Second-order local defect of the rational CPTP channel.** With `a = ‖Γ‖/2 + ‖Heff‖` and
`ℓ = ∑ ‖L_μ‖²`, for every `τ ≥ 0` and every right resolvent `Res` of `1 + X` with `‖Res‖ ≤ 1`,
`‖Φ_τ(ρ) − ρ − 2τ 𝓛ρ‖ ≤ (8a² + 4aℓ) τ² ‖ρ‖`. -/
theorem rationalChannel_defect (hτ : 0 ≤ τ) (hH : star Heff = Heff) (Res : 𝓗 →L[ℂ] 𝓗)
    (hinv : resolventArg τ Heff L * Res = 1) (hRes : ‖Res‖ ≤ 1) (ρ : 𝓗 →L[ℂ] 𝓗) :
    ‖rationalChannel τ Heff L Res ρ - ρ - ((2 * τ : ℝ) : ℂ) • gkslGen Heff L ρ‖
      ≤ (8 * (‖dissipator L‖ / 2 + ‖Heff‖) ^ 2
          + 4 * (‖dissipator L‖ / 2 + ‖Heff‖) * ∑ μ, ‖L μ‖ ^ 2) * τ ^ 2 * ‖ρ‖ := by
  set a := ‖dissipator L‖ / 2 + ‖Heff‖ with ha
  set ℓ := ∑ μ, ‖L μ‖ ^ 2 with hℓ
  set X := drift τ Heff L with hXdef
  set P := X * Res with hPdef
  have ha0 : 0 ≤ a := by positivity
  have hX : ‖X‖ ≤ τ * a := norm_drift_le τ Heff L hτ
  have hP : ‖P‖ ≤ τ * a :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg X, norm_nonneg Res])
  have hRes1 : Res = 1 - P := by
    have h := hinv
    unfold resolventArg at h
    rw [add_mul, one_mul] at h
    exact eq_sub_of_add_eq h
  have hsR : star Res = 1 - star P := by rw [hRes1, star_sub, star_one]
  have hXP : X * P = X - P := by
    have h : P = X * (1 - P) := by
      conv_lhs => rw [hPdef]
      rw [← hRes1]
    rw [mul_sub, mul_one, eq_sub_iff_add_eq] at h
    exact eq_sub_of_add_eq (by rw [add_comm]; exact h)
  have hK0 : kraus0 τ Heff L Res = 1 - (2 : ℂ) • P := by
    unfold kraus0
    rw [← hXdef, sub_mul, one_mul, ← hPdef, two_smul]
    conv_lhs => rw [hRes1]
    abel
  have hsK0 : star (kraus0 τ Heff L Res) = 1 - (2 : ℂ) • star P := by
    rw [hK0, star_sub, star_one, star_smul]
    simp
  -- the jump part
  have hJ : ∑ μ, krausJump τ L Res μ * ρ * star (krausJump τ L Res μ)
      = ((2 * τ : ℝ) : ℂ) • ∑ μ, L μ * (Res * ρ * star Res) * star (L μ) := by
    have hc : ((Real.sqrt (2 * τ) : ℝ) : ℂ) * ((Real.sqrt (2 * τ) : ℝ) : ℂ)
        = ((2 * τ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 2 * τ)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    unfold krausJump
    rw [star_smul, star_mul,
      show star ((Real.sqrt (2*τ):ℝ):ℂ) = ((Real.sqrt (2*τ):ℝ):ℂ) from by
        rw [Complex.star_def, Complex.conj_ofReal]]
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hc]
    noncomm_ring
  have hQ : Res * ρ * star Res - ρ = -(P * ρ * star Res) - ρ * star P := by
    calc Res * ρ * star Res - ρ = (1 - P) * ρ * star Res - ρ := by rw [← hRes1]
      _ = ρ * star Res - P * ρ * star Res - ρ := by noncomm_ring
      _ = ρ * (1 - star P) - P * ρ * star Res - ρ := by rw [← hsR]
      _ = -(P * ρ * star Res) - ρ * star P := by noncomm_ring
  -- the key decomposition
  have hdec : rationalChannel τ Heff L Res ρ - ρ - ((2 * τ : ℝ) : ℂ) • gkslGen Heff L ρ
      = ((2 : ℂ) • ((X * P) * ρ) + (2 : ℂ) • (ρ * star (X * P)) + (4 : ℂ) • (P * ρ * star P))
        + ((2 * τ : ℝ) : ℂ) • ∑ μ, L μ * (Res * ρ * star Res - ρ) * star (L μ) := by
    rw [two_tau_gkslGen τ Heff L hH ρ]
    unfold rationalChannel
    rw [hsK0, hK0, hJ, hXP, star_sub]
    simp only [Finset.sum_sub_distrib, mul_sub, sub_mul, smul_sub]
    simp only [mul_add, add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_sub, smul_smul, one_mul, mul_one, mul_assoc]
    module
  rw [hdec]
  -- bounds
  have hsP : ‖star P‖ ≤ τ * a := by rw [norm_star]; exact hP
  have hXPn : ‖X * P‖ ≤ (τ * a) * (τ * a) :=
    (norm_mul_le _ _).trans (mul_le_mul hX hP (norm_nonneg _) (by positivity))
  have hρ := norm_nonneg ρ
  have hT1 : ‖(2 : ℂ) • ((X * P) * ρ)‖ ≤ 2 * ((τ * a) * (τ * a)) * ‖ρ‖ := by
    rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := (norm_mul_le (X * P) ρ).trans (mul_le_mul_of_nonneg_right hXPn hρ)
    linarith
  have hT2 : ‖(2 : ℂ) • (ρ * star (X * P))‖ ≤ 2 * ((τ * a) * (τ * a)) * ‖ρ‖ := by
    rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have : ‖ρ * star (X * P)‖ ≤ (τ * a) * (τ * a) * ‖ρ‖ := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star, mul_comm]
      exact mul_le_mul_of_nonneg_right hXPn hρ
    linarith
  have hT3 : ‖(4 : ℂ) • (P * ρ * star P)‖ ≤ 4 * ((τ * a) * (τ * a)) * ‖ρ‖ := by
    rw [norm_smul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    suffices h : ‖P * ρ * star P‖ ≤ (τ * a) * (τ * a) * ‖ρ‖ by linarith
    calc ‖P * ρ * star P‖ ≤ ‖P‖ * ‖ρ‖ * ‖star P‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (τ * a) * ‖ρ‖ * (τ * a) := by gcongr
      _ = (τ * a) * (τ * a) * ‖ρ‖ := by ring
  have hQn : ‖Res * ρ * star Res - ρ‖ ≤ 2 * (τ * a) * ‖ρ‖ := by
    rw [hQ]
    have hsRes : ‖star Res‖ ≤ 1 := by rw [norm_star]; exact hRes
    have e1 : ‖P * ρ * star Res‖ ≤ (τ * a) * ‖ρ‖ :=
      calc ‖P * ρ * star Res‖ ≤ ‖P‖ * ‖ρ‖ * ‖star Res‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (τ * a) * ‖ρ‖ * 1 := by gcongr
        _ = (τ * a) * ‖ρ‖ := mul_one _
    have e2 : ‖ρ * star P‖ ≤ (τ * a) * ‖ρ‖ :=
      (norm_mul_le _ _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsP hρ)
    calc ‖-(P * ρ * star Res) - ρ * star P‖ ≤ ‖P * ρ * star Res‖ + ‖ρ * star P‖ := by
          rw [sub_eq_add_neg, ← neg_add]; rw [norm_neg]; exact norm_add_le _ _
      _ ≤ 2 * (τ * a) * ‖ρ‖ := by linarith
  have hJn : ‖((2 * τ : ℝ) : ℂ) • ∑ μ, L μ * (Res * ρ * star Res - ρ) * star (L μ)‖
      ≤ 2 * τ * (ℓ * (2 * (τ * a) * ‖ρ‖)) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    rw [hℓ, Finset.sum_mul]
    refine Finset.sum_le_sum fun μ _ => ?_
    calc ‖L μ * (Res * ρ * star Res - ρ) * star (L μ)‖
        ≤ ‖L μ‖ * ‖Res * ρ * star Res - ρ‖ * ‖star (L μ)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖L μ‖ ^ 2 * ‖Res * ρ * star Res - ρ‖ := by rw [norm_star]; ring
      _ ≤ ‖L μ‖ ^ 2 * (2 * (τ * a) * ‖ρ‖) := by gcongr
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hT1 hT2)) hT3)) hJn).trans (le_of_eq ?_)
  ring

end Lindblad

/-! ## Part II. The annealed Rademacher–Cayley channel and the GKSL generator -/

open Complex

section Cayley

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- Neumann-series resolvent `(1 + i G)⁻¹ = ∑ₙ (−iG)ⁿ`. -/
noncomputable def cayleyRes (G : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 := ∑' n : ℕ, (-(I • G)) ^ n

/-- The Cayley transform `U = (1 − iG)(1 + iG)⁻¹`. -/
noncomputable def cayley (G : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 := (1 - I • G) * cayleyRes G

theorem norm_neg_I_smul (G : 𝓗 →L[ℂ] 𝓗) : ‖-(I • G)‖ = ‖G‖ := by
  rw [norm_neg, norm_smul, Complex.norm_I, one_mul]

theorem norm_one_le : ‖(1 : 𝓗 →L[ℂ] 𝓗)‖ ≤ 1 := ContinuousLinearMap.norm_id_le

theorem one_add_mul_cayleyRes (G : 𝓗 →L[ℂ] 𝓗) (hG : ‖G‖ < 1) :
    (1 + I • G) * cayleyRes G = 1 := by
  have := mul_neg_geom_series (-(I • G)) (by rwa [norm_neg_I_smul])
  simpa [cayleyRes, sub_neg_eq_add] using this

theorem cayleyRes_mul_one_add (G : 𝓗 →L[ℂ] 𝓗) (hG : ‖G‖ < 1) :
    cayleyRes G * (1 + I • G) = 1 := by
  have := geom_series_mul_neg (-(I • G)) (by rwa [norm_neg_I_smul])
  simpa [cayleyRes, sub_neg_eq_add] using this

theorem norm_cayleyRes_le (G : 𝓗 →L[ℂ] 𝓗) (hG : ‖G‖ < 1) :
    ‖cayleyRes G‖ ≤ (1 - ‖G‖)⁻¹ := by
  have h := tsum_geometric_le_of_norm_lt_one (-(I • G)) (by rwa [norm_neg_I_smul])
  rw [norm_neg_I_smul] at h
  have h1 := (norm_one_le : ‖(1 : 𝓗 →L[ℂ] 𝓗)‖ ≤ 1)
  unfold cayleyRes; linarith

theorem norm_cayleyRes_le_two (G : 𝓗 →L[ℂ] 𝓗) (hG : ‖G‖ ≤ 1 / 2) :
    ‖cayleyRes G‖ ≤ 2 := by
  refine (norm_cayleyRes_le G (by linarith)).trans ?_
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- `K = 1 − (iG) K`. -/
theorem cayleyRes_eq (G : 𝓗 →L[ℂ] 𝓗) (hG : ‖G‖ < 1) :
    cayleyRes G = 1 - (I • G) * cayleyRes G := by
  have h := one_add_mul_cayleyRes G hG
  rw [add_mul, one_mul] at h
  exact eq_sub_of_add_eq h

theorem mul_cayleyRes_eq (G X : 𝓗 →L[ℂ] 𝓗) (hG : ‖G‖ < 1) :
    X * cayleyRes G = X - I • (X * G * cayleyRes G) := by
  conv_lhs => rw [cayleyRes_eq G hG]
  rw [mul_sub, mul_one, ← mul_assoc, mul_smul_comm, smul_mul_assoc]

theorem cayleyRes_commute (G : 𝓗 →L[ℂ] 𝓗) (hG : ‖G‖ < 1) :
    G * cayleyRes G = cayleyRes G * G := by
  have h1 := one_add_mul_cayleyRes G hG
  have h2 := cayleyRes_mul_one_add G hG
  rw [add_mul, one_mul] at h1
  rw [mul_add, mul_one] at h2
  have h3 : (I • G) * cayleyRes G = cayleyRes G * (I • G) := by
    have := h1.trans h2.symm
    exact add_left_cancel this
  rw [smul_mul_assoc, mul_smul_comm] at h3
  exact smul_right_injective _ Complex.I_ne_zero h3

theorem cayley_eq (G : 𝓗 →L[ℂ] 𝓗) (hG : ‖G‖ < 1) :
    cayley G = 1 - (2 : ℂ) • ((I • G) * cayleyRes G) := by
  have h := cayleyRes_eq G hG
  unfold cayley
  rw [sub_mul, one_mul]
  nth_rewrite 1 [h]
  module

/-- Second-order Cayley decomposition `U = 1 + a + b`, `a = −2iG`,
`b = −2G² + 2i G³K`. -/
theorem cayley_decomp2 (G : 𝓗 →L[ℂ] 𝓗) (hG : ‖G‖ < 1) :
    cayley G = 1 + (-(2 : ℂ) * I) • G
      + (-(2 : ℂ) • (G * G) + ((2 : ℂ) * I) • (G * G * G * cayleyRes G)) := by
  have h1 : (I • G) * cayleyRes G = I • G + G * G * cayleyRes G := by
    rw [mul_cayleyRes_eq G (I • G) hG, smul_mul_assoc, smul_mul_assoc, smul_smul, I_mul_I]
    module
  have h2 := mul_cayleyRes_eq G (G * G) hG
  rw [cayley_eq G hG, h1, h2]
  module

/-- Fourth-order Cayley decomposition `U = 1 + e + I•r + W`. -/
theorem cayley_decomp4 (G : 𝓗 →L[ℂ] 𝓗) (hG : ‖G‖ < 1) :
    cayley G = 1 + -(2 : ℂ) • (G * G) + I • (-(2 : ℂ) • G + (2 : ℂ) • (G * G * G))
      + (2 : ℂ) • (G * G * G * G * cayleyRes G) := by
  have h3 := mul_cayleyRes_eq G (G * G * G) hG
  rw [cayley_decomp2 G hG, h3]
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring

theorem star_cayleyRes (G : 𝓗 →L[ℂ] 𝓗) (hGs : star G = G) (hG : ‖G‖ < 1) :
    star (cayleyRes G) = cayleyRes (-G) := by
  have hn : ‖-G‖ < 1 := by rwa [norm_neg]
  have hs : star (1 + I • G) = 1 + I • (-G) := by
    rw [star_add, star_one, star_smul, hGs, Complex.star_def, Complex.conj_I, smul_neg, neg_smul]
  have hl : star (cayleyRes G) * (1 + I • (-G)) = 1 := by
    rw [← hs, ← star_mul, one_add_mul_cayleyRes G hG, star_one]
  calc star (cayleyRes G) = star (cayleyRes G) * ((1 + I • (-G)) * cayleyRes (-G)) := by
        rw [one_add_mul_cayleyRes (-G) hn, mul_one]
    _ = cayleyRes (-G) := by rw [← mul_assoc, hl, one_mul]

theorem star_cayley (G : 𝓗 →L[ℂ] 𝓗) (hGs : star G = G) (hG : ‖G‖ < 1) :
    star (cayley G) = cayleyRes (-G) * (1 + I • G) := by
  unfold cayley
  rw [star_mul, star_cayleyRes G hGs hG, star_sub, star_one, star_smul, hGs, Complex.star_def,
    Complex.conj_I, neg_smul, sub_neg_eq_add]

/-- **Unitarity of the Cayley transform** of a self-adjoint `G` with `‖G‖ < 1`. -/
theorem cayley_unitary (G : 𝓗 →L[ℂ] 𝓗) (hGs : star G = G) (hG : ‖G‖ < 1) :
    star (cayley G) * cayley G = 1 ∧ cayley G * star (cayley G) = 1 := by
  have hn : ‖-G‖ < 1 := by rwa [norm_neg]
  have hK1 := one_add_mul_cayleyRes G hG
  have hK2 := cayleyRes_mul_one_add G hG
  have hL1 := one_add_mul_cayleyRes (-G) hn
  have hL2 := cayleyRes_mul_one_add (-G) hn
  have hcomm : (1 + I • G) * (1 - I • G) = (1 - I • G) * (1 + I • G) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]; abel
  have hneg : (1 : 𝓗 →L[ℂ] 𝓗) + I • (-G) = 1 - I • G := by rw [smul_neg, sub_eq_add_neg]
  rw [hneg] at hL1 hL2
  have hcG : (1 + I • G) * cayleyRes (-G) = cayleyRes (-G) * (1 + I • G) := by
    have hc := cayleyRes_commute (-G) hn
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    rw [neg_mul, mul_neg] at hc
    rw [neg_inj.mp hc]
  constructor
  · rw [star_cayley G hGs hG]
    unfold cayley
    calc cayleyRes (-G) * (1 + I • G) * ((1 - I • G) * cayleyRes G)
        = cayleyRes (-G) * ((1 + I • G) * (1 - I • G)) * cayleyRes G := by simp only [mul_assoc]
      _ = cayleyRes (-G) * ((1 - I • G) * (1 + I • G)) * cayleyRes G := by rw [hcomm]
      _ = (cayleyRes (-G) * (1 - I • G)) * ((1 + I • G) * cayleyRes G) := by simp only [mul_assoc]
      _ = 1 := by rw [hL2, hK1, one_mul]
  · rw [star_cayley G hGs hG]
    unfold cayley
    calc (1 - I • G) * cayleyRes G * (cayleyRes (-G) * (1 + I • G))
        = (1 - I • G) * cayleyRes G * ((1 + I • G) * cayleyRes (-G)) := by rw [hcG]
      _ = (1 - I • G) * (cayleyRes G * (1 + I • G)) * cayleyRes (-G) := by simp only [mul_assoc]
      _ = 1 := by rw [hK2, mul_one, hL1]

theorem norm_mul3_le (x ρ y : 𝓗 →L[ℂ] 𝓗) : ‖x * ρ * y‖ ≤ ‖x‖ * ‖ρ‖ * ‖y‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- The second-order main part `ρ − 2i[G,ρ] − 2{G²,ρ} + 4GρG` of `UρU*`. -/
noncomputable def cayleyMain (G ρ : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  ρ - ((2 : ℂ) * I) • (G * ρ - ρ * G) - (2 : ℂ) • (G * G * ρ + ρ * (G * G))
    + (4 : ℂ) • (G * ρ * G)

/-- **Second-order Cayley conjugation expansion with explicit cubic remainder.** -/
theorem cayley_conj_expansion (G ρ : 𝓗 →L[ℂ] 𝓗) (hGs : star G = G) (hg : ‖G‖ ≤ 1 / 2) :
    ‖cayley G * ρ * star (cayley G) - cayleyMain G ρ‖ ≤ 32 * ‖G‖ ^ 3 * ‖ρ‖ := by
  have hG : ‖G‖ < 1 := by linarith
  set K := cayleyRes G with hKdef
  set Z := G * G * G * K with hZdef
  set a : 𝓗 →L[ℂ] 𝓗 := (-(2 : ℂ) * I) • G with ha
  set b : 𝓗 →L[ℂ] 𝓗 := -(2 : ℂ) • (G * G) + ((2 : ℂ) * I) • Z with hb
  set a' : 𝓗 →L[ℂ] 𝓗 := ((2 : ℂ) * I) • G with ha'
  set b' : 𝓗 →L[ℂ] 𝓗 := -(2 : ℂ) • (G * G) + (-(2 : ℂ) * I) • star Z with hb'
  have hU : cayley G = 1 + a + b := cayley_decomp2 G hG
  have hsa : star a = a' := by
    rw [ha, ha', star_smul, hGs]
    simp [Complex.star_def, map_mul, Complex.conj_I]
  have hsb : star b = b' := by
    rw [hb, hb', star_add, star_smul, star_smul, star_mul, hGs]
    simp [Complex.star_def, map_mul, Complex.conj_I]
  have hUs : star (cayley G) = 1 + a' + b' := by rw [hU, star_add, star_add, star_one, hsa, hsb]
  have hexp : cayley G * ρ * star (cayley G)
      = ρ + (a * ρ + ρ * a') + (b * ρ + ρ * b') + a * ρ * a'
        + (a * ρ * b' + b * ρ * a' + b * ρ * b') := by
    rw [hUs, hU]; noncomm_ring
  have f1 : a * ρ + ρ * a' = -((2 : ℂ) * I) • (G * ρ - ρ * G) := by
    rw [ha, ha', smul_mul_assoc, mul_smul_comm]; module
  have f2 : a * ρ * a' = (4 : ℂ) • (G * ρ * G) := by
    rw [ha, ha', smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1; ring_nf; rw [I_sq]; ring
  have f3 : b * ρ + ρ * b' = -(2 : ℂ) • (G * G * ρ + ρ * (G * G))
      + ((2 : ℂ) * I) • (Z * ρ) + (-(2 : ℂ) * I) • (ρ * star Z) := by
    rw [hb, hb']
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  have hrem : cayley G * ρ * star (cayley G) - cayleyMain G ρ
      = ((2 : ℂ) * I) • (Z * ρ) + (-(2 : ℂ) * I) • (ρ * star Z)
        + (a * ρ * b' + b * ρ * a' + b * ρ * b') := by
    rw [hexp, f1, f2, f3, cayleyMain]; module
  rw [hrem]
  -- norm bounds
  set g := ‖G‖ with hgdef
  have hg0 : 0 ≤ g := norm_nonneg _
  have hK : ‖K‖ ≤ 2 := norm_cayleyRes_le_two G hg
  have hZ : ‖Z‖ ≤ 2 * g ^ 3 := by
    calc ‖Z‖ ≤ ‖G * G * G‖ * ‖K‖ := norm_mul_le _ _
      _ ≤ (g * g * g) * 2 := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) hg0)
      _ = 2 * g ^ 3 := by ring
  have hsZ : ‖star Z‖ ≤ 2 * g ^ 3 := by rw [norm_star]; exact hZ
  have hGG : ‖G * G‖ ≤ g ^ 2 := by rw [sq]; exact norm_mul_le _ _
  have hna : ‖a‖ = 2 * g := by
    rw [ha, norm_smul, norm_mul, norm_neg, Complex.norm_I, mul_one]; norm_num [hgdef]
  have hna' : ‖a'‖ = 2 * g := by
    rw [ha', norm_smul, norm_mul, Complex.norm_I, mul_one]; norm_num [hgdef]
  have hg3 : g ^ 3 ≤ g ^ 2 / 2 := by nlinarith [sq_nonneg g]
  have hnb : ‖b‖ ≤ 4 * g ^ 2 := by
    rw [hb]
    calc ‖-(2 : ℂ) • (G * G) + ((2 : ℂ) * I) • Z‖
        ≤ ‖-(2 : ℂ) • (G * G)‖ + ‖((2 : ℂ) * I) • Z‖ := norm_add_le _ _
      _ = 2 * ‖G * G‖ + 2 * ‖Z‖ := by rw [norm_smul, norm_smul]; simp [Complex.norm_I]
      _ ≤ 2 * g ^ 2 + 2 * (2 * g ^ 3) := by gcongr
      _ ≤ 4 * g ^ 2 := by nlinarith
  have hnb' : ‖b'‖ ≤ 4 * g ^ 2 := by rw [← hsb, norm_star]; exact hnb
  have hρ0 : 0 ≤ ‖ρ‖ := norm_nonneg _
  have t1 : ‖((2 : ℂ) * I) • (Z * ρ)‖ ≤ 4 * g ^ 3 * ‖ρ‖ := by
    rw [norm_smul]; simp only [norm_mul, Complex.norm_I, mul_one]
    calc ‖(2 : ℂ)‖ * ‖Z * ρ‖ ≤ 2 * (‖Z‖ * ‖ρ‖) := by
          rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; gcongr; exact norm_mul_le _ _
      _ ≤ 2 * ((2 * g ^ 3) * ‖ρ‖) := by gcongr
      _ = 4 * g ^ 3 * ‖ρ‖ := by ring
  have t2 : ‖(-(2 : ℂ) * I) • (ρ * star Z)‖ ≤ 4 * g ^ 3 * ‖ρ‖ := by
    rw [norm_smul]; simp only [norm_mul, norm_neg, Complex.norm_I, mul_one]
    calc ‖(2 : ℂ)‖ * ‖ρ * star Z‖ ≤ 2 * (‖ρ‖ * ‖star Z‖) := by
          rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; gcongr; exact norm_mul_le _ _
      _ ≤ 2 * (‖ρ‖ * (2 * g ^ 3)) := by gcongr
      _ = 4 * g ^ 3 * ‖ρ‖ := by ring
  have t3 : ‖a * ρ * b'‖ ≤ 8 * g ^ 3 * ‖ρ‖ := by
    calc ‖a * ρ * b'‖ ≤ ‖a‖ * ‖ρ‖ * ‖b'‖ := norm_mul3_le _ _ _
      _ ≤ (2 * g) * ‖ρ‖ * (4 * g ^ 2) := by rw [hna]; gcongr
      _ = 8 * g ^ 3 * ‖ρ‖ := by ring
  have t4 : ‖b * ρ * a'‖ ≤ 8 * g ^ 3 * ‖ρ‖ := by
    calc ‖b * ρ * a'‖ ≤ ‖b‖ * ‖ρ‖ * ‖a'‖ := norm_mul3_le _ _ _
      _ ≤ (4 * g ^ 2) * ‖ρ‖ * (2 * g) := by rw [hna']; gcongr
      _ = 8 * g ^ 3 * ‖ρ‖ := by ring
  have t5 : ‖b * ρ * b'‖ ≤ 8 * g ^ 3 * ‖ρ‖ := by
    calc ‖b * ρ * b'‖ ≤ ‖b‖ * ‖ρ‖ * ‖b'‖ := norm_mul3_le _ _ _
      _ ≤ (4 * g ^ 2) * ‖ρ‖ * (4 * g ^ 2) := by gcongr
      _ = 16 * g ^ 4 * ‖ρ‖ := by ring
      _ ≤ 8 * g ^ 3 * ‖ρ‖ := by
          have : g ^ 4 ≤ g ^ 3 / 2 := by nlinarith [pow_nonneg hg0 3]
          nlinarith
  calc ‖((2 : ℂ) * I) • (Z * ρ) + (-(2 : ℂ) * I) • (ρ * star Z)
        + (a * ρ * b' + b * ρ * a' + b * ρ * b')‖
      ≤ ‖((2 : ℂ) * I) • (Z * ρ)‖ + ‖(-(2 : ℂ) * I) • (ρ * star Z)‖
        + (‖a * ρ * b'‖ + ‖b * ρ * a'‖ + ‖b * ρ * b'‖) := by
        refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 4 * g ^ 3 * ‖ρ‖ + 4 * g ^ 3 * ‖ρ‖ + (8 * g ^ 3 * ‖ρ‖ + 8 * g ^ 3 * ‖ρ‖ + 8 * g ^ 3 * ‖ρ‖) := by
        gcongr
    _ = 32 * g ^ 3 * ‖ρ‖ := by ring

/-- **Fourth-order even (Rademacher-symmetric) Cayley expansion.** Averaging the conjugations by
`U(G)` and `U(−G)` cancels every odd order exactly, leaving a quartic remainder. -/
theorem cayley_conj_even_expansion (G ρ : 𝓗 →L[ℂ] 𝓗) (hGs : star G = G) (hg : ‖G‖ ≤ 1 / 2) :
    ‖(1 / 2 : ℂ) • (cayley G * ρ * star (cayley G) + cayley (-G) * ρ * star (cayley (-G)))
      - (ρ - (2 : ℂ) • (G * G * ρ + ρ * (G * G)) + (4 : ℂ) • (G * ρ * G))‖
      ≤ 38 * ‖G‖ ^ 4 * ‖ρ‖ := by
  have hG : ‖G‖ < 1 := by linarith
  have hn : ‖-G‖ < 1 := by rwa [norm_neg]
  set K := cayleyRes G with hKdef
  set K2 := cayleyRes (-G) with hK2def
  set s : 𝓗 →L[ℂ] 𝓗 := G * G * G with hs
  set e : 𝓗 →L[ℂ] 𝓗 := -(2 : ℂ) • (G * G) with he
  set r : 𝓗 →L[ℂ] 𝓗 := -(2 : ℂ) • G + (2 : ℂ) • s with hr
  set o : 𝓗 →L[ℂ] 𝓗 := I • r with ho
  set W : 𝓗 →L[ℂ] 𝓗 := (2 : ℂ) • (G * G * G * G * K) with hW
  set W2 : 𝓗 →L[ℂ] 𝓗 := (2 : ℂ) • (G * G * G * G * K2) with hW2
  have hU : cayley G = 1 + e + o + W := cayley_decomp4 G hG
  have hU2 : cayley (-G) = 1 + e - o + W2 := by
    rw [cayley_decomp4 (-G) hn, he, ho, hr, hs, hW2]
    simp only [neg_mul, mul_neg, neg_neg]
    module
  have hse : star e = e := by
    rw [he, star_smul, star_mul, hGs]; simp
  have hsr : star r = r := by
    rw [hr, hs, star_add, star_smul, star_smul, star_mul, star_mul, hGs]; simp [mul_assoc]
  have hso : star o = -o := by
    rw [ho, star_smul, hsr, Complex.star_def, Complex.conj_I, neg_smul]
  have hUs : star (cayley G) = 1 + e - o + star W := by
    rw [hU, star_add, star_add, star_add, star_one, hse, hso]; abel
  have hU2s : star (cayley (-G)) = 1 + e + o + star W2 := by
    rw [hU2, star_add, star_sub, star_add, star_one, hse, hso]; abel
  have hsum : cayley G * ρ * star (cayley G) + cayley (-G) * ρ * star (cayley (-G))
      = ((1 + e + o) * ρ * (1 + e - o) + (1 + e - o) * ρ * (1 + e + o))
        + ((1 + e + o) * ρ * star W + W * ρ * (1 + e - o) + W * ρ * star W
          + (1 + e - o) * ρ * star W2 + W2 * ρ * (1 + e + o) + W2 * ρ * star W2) := by
    rw [hUs, hU2s, hU, hU2]; noncomm_ring
  have hPQ : (1 + e + o) * ρ * (1 + e - o) + (1 + e - o) * ρ * (1 + e + o)
      = (ρ + (e * ρ + ρ * e) + e * ρ * e - o * ρ * o)
        + (ρ + (e * ρ + ρ * e) + e * ρ * e - o * ρ * o) := by noncomm_ring
  have hoo : o * ρ * o = -(r * ρ * r) := by
    rw [ho, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I, neg_one_smul]
  have hrr : r * ρ * r = (4 : ℂ) • (G * ρ * G)
      + (4 : ℂ) • (-(G * ρ * s) - s * ρ * G + s * ρ * s) := by
    rw [hr]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
  have heρ : e * ρ + ρ * e = -(2 : ℂ) • (G * G * ρ + ρ * (G * G)) := by
    rw [he]; simp only [smul_mul_assoc, mul_smul_comm]; module
  have hid : (1 / 2 : ℂ) • (cayley G * ρ * star (cayley G) + cayley (-G) * ρ * star (cayley (-G)))
      - (ρ - (2 : ℂ) • (G * G * ρ + ρ * (G * G)) + (4 : ℂ) • (G * ρ * G))
      = e * ρ * e + (4 : ℂ) • (-(G * ρ * s) - s * ρ * G + s * ρ * s)
        + (1 / 2 : ℂ) • ((1 + e + o) * ρ * star W + W * ρ * (1 + e - o) + W * ρ * star W
          + (1 + e - o) * ρ * star W2 + W2 * ρ * (1 + e + o) + W2 * ρ * star W2) := by
    rw [hsum, hPQ, hoo, hrr, heρ]; module
  rw [hid]
  set g := ‖G‖ with hgdef
  have hg0 : 0 ≤ g := norm_nonneg _
  have hρ0 : 0 ≤ ‖ρ‖ := norm_nonneg _
  have hg2 : g ^ 2 ≤ 1 / 4 := by nlinarith
  have hGG : ‖G * G‖ ≤ g ^ 2 := by rw [sq]; exact norm_mul_le _ _
  have hns : ‖s‖ ≤ g ^ 3 := by
    rw [hs]
    calc ‖G * G * G‖ ≤ ‖G * G‖ * ‖G‖ := norm_mul_le _ _
      _ ≤ g ^ 2 * g := by gcongr
      _ = g ^ 3 := by ring
  have hne : ‖e‖ ≤ 2 * g ^ 2 := by
    rw [he, norm_smul]; simp only [norm_neg]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; gcongr
  have hnr : ‖r‖ ≤ 2 * g + 2 * g ^ 3 := by
    rw [hr]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
    gcongr
  have hno : ‖o‖ ≤ 2 * g + 2 * g ^ 3 := by
    rw [ho, norm_smul, Complex.norm_I, one_mul]; exact hnr
  have hG4 : ∀ L : 𝓗 →L[ℂ] 𝓗, ‖L‖ ≤ 2 → ‖(2 : ℂ) • (G * G * G * G * L)‖ ≤ 4 * g ^ 4 := by
    intro L hL
    rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have : ‖G * G * G * G * L‖ ≤ g ^ 4 * 2 := by
      calc ‖G * G * G * G * L‖ ≤ ‖G * G * G * G‖ * ‖L‖ := norm_mul_le _ _
        _ ≤ (g ^ 3 * g) * 2 := by
            gcongr
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hns hg0)
        _ = g ^ 4 * 2 := by ring
    nlinarith
  have hnW : ‖W‖ ≤ 4 * g ^ 4 := hG4 K (norm_cayleyRes_le_two G hg)
  have hnW2 : ‖W2‖ ≤ 4 * g ^ 4 := hG4 K2 (norm_cayleyRes_le_two (-G) (by rwa [norm_neg]))
  have hnWs : ‖star W‖ ≤ 4 * g ^ 4 := by rw [norm_star]; exact hnW
  have hnW2s : ‖star W2‖ ≤ 4 * g ^ 4 := by rw [norm_star]; exact hnW2
  have h1 : ‖(1 : 𝓗 →L[ℂ] 𝓗)‖ ≤ 1 := norm_one_le
  have hP : ‖1 + e + o‖ ≤ 3 := by
    calc ‖1 + e + o‖ ≤ ‖(1 : 𝓗 →L[ℂ] 𝓗)‖ + ‖e‖ + ‖o‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 + 2 * g ^ 2 + (2 * g + 2 * g ^ 3) := by gcongr
      _ ≤ 3 := by nlinarith [pow_nonneg hg0 3]
  have hQ : ‖1 + e - o‖ ≤ 3 := by
    calc ‖1 + e - o‖ ≤ ‖(1 : 𝓗 →L[ℂ] 𝓗)‖ + ‖e‖ + ‖o‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 + 2 * g ^ 2 + (2 * g + 2 * g ^ 3) := by gcongr
      _ ≤ 3 := by nlinarith [pow_nonneg hg0 3]
  have hg8 : 16 * g ^ 8 ≤ g ^ 4 := by
    have : g ^ 4 ≤ 1 / 16 := by nlinarith
    nlinarith [pow_nonneg hg0 4]
  have te : ‖e * ρ * e‖ ≤ 4 * g ^ 4 * ‖ρ‖ := by
    calc ‖e * ρ * e‖ ≤ ‖e‖ * ‖ρ‖ * ‖e‖ := norm_mul3_le _ _ _
      _ ≤ (2 * g ^ 2) * ‖ρ‖ * (2 * g ^ 2) := by gcongr
      _ = 4 * g ^ 4 * ‖ρ‖ := by ring
  have tT : ‖(4 : ℂ) • (-(G * ρ * s) - s * ρ * G + s * ρ * s)‖ ≤ 9 * g ^ 4 * ‖ρ‖ := by
    rw [norm_smul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have a1 : ‖G * ρ * s‖ ≤ g * ‖ρ‖ * g ^ 3 :=
      (norm_mul3_le _ _ _).trans (by gcongr)
    have a2 : ‖s * ρ * G‖ ≤ g ^ 3 * ‖ρ‖ * g :=
      (norm_mul3_le _ _ _).trans (by gcongr)
    have a3 : ‖s * ρ * s‖ ≤ g ^ 3 * ‖ρ‖ * g ^ 3 :=
      (norm_mul3_le _ _ _).trans (by gcongr)
    have hsum3 : ‖-(G * ρ * s) - s * ρ * G + s * ρ * s‖
        ≤ ‖G * ρ * s‖ + ‖s * ρ * G‖ + ‖s * ρ * s‖ := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) le_rfl)
      rw [norm_neg]
    have hg6 : 4 * (g ^ 3 * ‖ρ‖ * g ^ 3) ≤ g ^ 4 * ‖ρ‖ := by
      have : 4 * g ^ 6 ≤ g ^ 4 := by nlinarith [pow_nonneg hg0 4]
      nlinarith
    nlinarith
  have tR : ‖(1 / 2 : ℂ) • ((1 + e + o) * ρ * star W + W * ρ * (1 + e - o) + W * ρ * star W
          + (1 + e - o) * ρ * star W2 + W2 * ρ * (1 + e + o) + W2 * ρ * star W2)‖
      ≤ 25 * g ^ 4 * ‖ρ‖ := by
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have b1 : ‖(1 + e + o) * ρ * star W‖ ≤ 3 * ‖ρ‖ * (4 * g ^ 4) :=
      (norm_mul3_le _ _ _).trans (by gcongr)
    have b2 : ‖W * ρ * (1 + e - o)‖ ≤ (4 * g ^ 4) * ‖ρ‖ * 3 :=
      (norm_mul3_le _ _ _).trans (by gcongr)
    have b3 : ‖W * ρ * star W‖ ≤ (4 * g ^ 4) * ‖ρ‖ * (4 * g ^ 4) :=
      (norm_mul3_le _ _ _).trans (by gcongr)
    have b4 : ‖(1 + e - o) * ρ * star W2‖ ≤ 3 * ‖ρ‖ * (4 * g ^ 4) :=
      (norm_mul3_le _ _ _).trans (by gcongr)
    have b5 : ‖W2 * ρ * (1 + e + o)‖ ≤ (4 * g ^ 4) * ‖ρ‖ * 3 :=
      (norm_mul3_le _ _ _).trans (by gcongr)
    have b6 : ‖W2 * ρ * star W2‖ ≤ (4 * g ^ 4) * ‖ρ‖ * (4 * g ^ 4) :=
      (norm_mul3_le _ _ _).trans (by gcongr)
    have hs6 : ‖(1 + e + o) * ρ * star W + W * ρ * (1 + e - o) + W * ρ * star W
          + (1 + e - o) * ρ * star W2 + W2 * ρ * (1 + e + o) + W2 * ρ * star W2‖
        ≤ ‖(1 + e + o) * ρ * star W‖ + ‖W * ρ * (1 + e - o)‖ + ‖W * ρ * star W‖
          + ‖(1 + e - o) * ρ * star W2‖ + ‖W2 * ρ * (1 + e + o)‖ + ‖W2 * ρ * star W2‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_add_le _ _
    have hq : (4 * g ^ 4) * ‖ρ‖ * (4 * g ^ 4) ≤ g ^ 4 * ‖ρ‖ := by nlinarith
    nlinarith
  calc ‖e * ρ * e + (4 : ℂ) • (-(G * ρ * s) - s * ρ * G + s * ρ * s)
        + (1 / 2 : ℂ) • ((1 + e + o) * ρ * star W + W * ρ * (1 + e - o) + W * ρ * star W
          + (1 + e - o) * ρ * star W2 + W2 * ρ * (1 + e + o) + W2 * ρ * star W2)‖
      ≤ ‖e * ρ * e‖ + ‖(4 : ℂ) • (-(G * ρ * s) - s * ρ * G + s * ρ * s)‖
        + ‖(1 / 2 : ℂ) • ((1 + e + o) * ρ * star W + W * ρ * (1 + e - o) + W * ρ * star W
          + (1 + e - o) * ρ * star W2 + W2 * ρ * (1 + e + o) + W2 * ρ * star W2)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 4 * g ^ 4 * ‖ρ‖ + 9 * g ^ 4 * ‖ρ‖ + 25 * g ^ 4 * ‖ρ‖ := by gcongr
    _ = 38 * g ^ 4 * ‖ρ‖ := by ring

/-- The Rademacher step generators `G_± = τH ± √τ V`. -/
noncomputable def gPlus (τ : ℝ) (H V : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  (τ : ℂ) • H + (Real.sqrt τ : ℂ) • V

noncomputable def gMinus (τ : ℝ) (H V : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  (τ : ℂ) • H - (Real.sqrt τ : ℂ) • V

/-- **The annealed Rademacher–Cayley quantum channel** `Φ_τ ρ = ½(U₊ ρ U₊* + U₋ ρ U₋*)`. -/
noncomputable def annealedCayley (τ : ℝ) (H V ρ : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  (1 / 2 : ℂ) • (cayley (gPlus τ H V) * ρ * star (cayley (gPlus τ H V))
    + cayley (gMinus τ H V) * ρ * star (cayley (gMinus τ H V)))

/-- The GKSL (Lindblad) generator `−i[H,ρ] + (2VρV − {V², ρ})`. -/
noncomputable def gksl (H V ρ : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  -(I • (H * ρ - ρ * H)) + ((2 : ℂ) • (V * ρ * V) - (V * V * ρ + ρ * (V * V)))

theorem star_ofReal_smul (c : ℝ) (X : 𝓗 →L[ℂ] 𝓗) : star ((c : ℂ) • X) = (c : ℂ) • star X := by
  rw [star_smul, Complex.star_def, Complex.conj_ofReal]

theorem gPlus_selfAdjoint (τ : ℝ) {H V : 𝓗 →L[ℂ] 𝓗} (hH : star H = H) (hV : star V = V) :
    star (gPlus τ H V) = gPlus τ H V := by
  rw [gPlus, star_add, star_ofReal_smul, star_ofReal_smul, hH, hV]

theorem gMinus_selfAdjoint (τ : ℝ) {H V : 𝓗 →L[ℂ] 𝓗} (hH : star H = H) (hV : star V = V) :
    star (gMinus τ H V) = gMinus τ H V := by
  rw [gMinus, star_sub, star_ofReal_smul, star_ofReal_smul, hH, hV]

theorem norm_ofReal_smul {c : ℝ} (hc : 0 ≤ c) (X : 𝓗 →L[ℂ] 𝓗) : ‖(c : ℂ) • X‖ = c * ‖X‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]

theorem norm_gPlus_le {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (H V : 𝓗 →L[ℂ] 𝓗) :
    ‖gPlus τ H V‖ ≤ Real.sqrt τ * (‖H‖ + ‖V‖) := by
  have hst : τ ≤ Real.sqrt τ := by
    have h := Real.mul_self_sqrt hτ
    have h1 : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr hτ1
    nlinarith [Real.sqrt_nonneg τ]
  calc ‖gPlus τ H V‖ ≤ τ * ‖H‖ + Real.sqrt τ * ‖V‖ := by
        rw [gPlus]; refine (norm_add_le _ _).trans ?_
        rw [norm_ofReal_smul hτ, norm_ofReal_smul (Real.sqrt_nonneg τ)]
    _ ≤ Real.sqrt τ * ‖H‖ + Real.sqrt τ * ‖V‖ := by gcongr
    _ = _ := by ring

theorem norm_gMinus_le {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (H V : 𝓗 →L[ℂ] 𝓗) :
    ‖gMinus τ H V‖ ≤ Real.sqrt τ * (‖H‖ + ‖V‖) := by
  have hst : τ ≤ Real.sqrt τ := by
    have h := Real.mul_self_sqrt hτ
    have h1 : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr hτ1
    nlinarith [Real.sqrt_nonneg τ]
  calc ‖gMinus τ H V‖ ≤ τ * ‖H‖ + Real.sqrt τ * ‖V‖ := by
        rw [gMinus]; refine (norm_sub_le _ _).trans ?_
        rw [norm_ofReal_smul hτ, norm_ofReal_smul (Real.sqrt_nonneg τ)]
    _ ≤ Real.sqrt τ * ‖H‖ + Real.sqrt τ * ‖V‖ := by gcongr
    _ = _ := by ring

/-- **Unitality** `Φ_τ 1 = 1`. -/
theorem annealedCayley_unital {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) {H V : 𝓗 →L[ℂ] 𝓗}
    (hH : star H = H) (hV : star V = V) (hsmall : Real.sqrt τ * (‖H‖ + ‖V‖) < 1) :
    annealedCayley τ H V 1 = 1 := by
  have hp := (cayley_unitary _ (gPlus_selfAdjoint τ hH hV)
    ((norm_gPlus_le hτ hτ1 H V).trans_lt hsmall)).2
  have hm := (cayley_unitary _ (gMinus_selfAdjoint τ hH hV)
    ((norm_gMinus_le hτ hτ1 H V).trans_lt hsmall)).2
  rw [annealedCayley, mul_one, mul_one, hp, hm]; module

/-- **Kraus completeness / trace preservation** `½(U₊*U₊ + U₋*U₋) = 1`. -/
theorem annealedCayley_kraus_complete {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) {H V : 𝓗 →L[ℂ] 𝓗}
    (hH : star H = H) (hV : star V = V) (hsmall : Real.sqrt τ * (‖H‖ + ‖V‖) < 1) :
    (1 / 2 : ℂ) • (star (cayley (gPlus τ H V)) * cayley (gPlus τ H V)
      + star (cayley (gMinus τ H V)) * cayley (gMinus τ H V)) = 1 := by
  have hp := (cayley_unitary _ (gPlus_selfAdjoint τ hH hV)
    ((norm_gPlus_le hτ hτ1 H V).trans_lt hsmall)).1
  have hm := (cayley_unitary _ (gMinus_selfAdjoint τ hH hV)
    ((norm_gMinus_le hτ hτ1 H V).trans_lt hsmall)).1
  rw [hp, hm]; module

/-- **Positivity preservation**: `0 ≤ ρ → 0 ≤ Φ_τ ρ` (Loewner order on `𝓗 →L[ℂ] 𝓗`). -/
theorem annealedCayley_nonneg (τ : ℝ) (H V : 𝓗 →L[ℂ] 𝓗) {ρ : 𝓗 →L[ℂ] 𝓗} (hρ : 0 ≤ ρ) :
    0 ≤ annealedCayley τ H V ρ := by
  have hc : ∀ U : 𝓗 →L[ℂ] 𝓗, 0 ≤ U * ρ * star U := by
    intro U
    have := star_left_conjugate_nonneg hρ (star U)
    rwa [star_star] at this
  have hsum := add_nonneg (hc (cayley (gPlus τ H V))) (hc (cayley (gMinus τ H V)))
  rw [annealedCayley, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.coe_smul]
  exact smul_nonneg (by norm_num) hsum

/-- Averaging the second-order main parts over `G = a ± b`. -/
theorem cayleyMain_add_sub (a b ρ : 𝓗 →L[ℂ] 𝓗) :
    cayleyMain (a + b) ρ + cayleyMain (a - b) ρ
      = (2 : ℂ) • (ρ - ((2 : ℂ) * I) • (a * ρ - ρ * a)
        - (2 : ℂ) • ((a * a + b * b) * ρ + ρ * (a * a + b * b))
        + (4 : ℂ) • (a * ρ * a + b * ρ * b)) := by
  unfold cayleyMain
  simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
  module

/-- **Annealed Rademacher–Cayley derivation of the GKSL generator** (`O(τ^{3/2})`). For
self-adjoint bounded `H, V` and `0 < τ ≤ 1` with `√τ (‖H‖+‖V‖) ≤ 1/2`:
`‖Φ_τ ρ − ρ − 2τ · gksl H V ρ‖ ≤ (32(‖H‖+‖V‖)³ + 8‖H‖²) ‖ρ‖ τ√τ`. -/
theorem annealed_rademacher_cayley_to_gksl {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {H V : 𝓗 →L[ℂ] 𝓗} (hH : star H = H) (hV : star V = V)
    (hsmall : Real.sqrt τ * (‖H‖ + ‖V‖) ≤ 1 / 2) (ρ : 𝓗 →L[ℂ] 𝓗) :
    ‖annealedCayley τ H V ρ - ρ - (2 * (τ : ℂ)) • gksl H V ρ‖
      ≤ (32 * (‖H‖ + ‖V‖) ^ 3 + 8 * ‖H‖ ^ 2) * ‖ρ‖ * (τ * Real.sqrt τ) := by
  set st := Real.sqrt τ with hst_def
  have hst0 : 0 ≤ st := Real.sqrt_nonneg τ
  have hss : st * st = τ := Real.mul_self_sqrt hτ.le
  have hssC : (st : ℂ) * (st : ℂ) = (τ : ℂ) := by exact_mod_cast hss
  set a : 𝓗 →L[ℂ] 𝓗 := (τ : ℂ) • H with ha
  set b : 𝓗 →L[ℂ] 𝓗 := (st : ℂ) • V with hb
  have hgp : gPlus τ H V = a + b := rfl
  have hgm : gMinus τ H V = a - b := rfl
  set Gp := gPlus τ H V
  set Gm := gMinus τ H V
  have hp := norm_gPlus_le hτ.le hτ1 H V
  have hm := norm_gMinus_le hτ.le hτ1 H V
  have ep := cayley_conj_expansion Gp ρ (gPlus_selfAdjoint τ hH hV) (hp.trans hsmall)
  have em := cayley_conj_expansion Gm ρ (gMinus_selfAdjoint τ hH hV) (hm.trans hsmall)
  set Rp := cayley Gp * ρ * star (cayley Gp) - cayleyMain Gp ρ
  set Rm := cayley Gm * ρ * star (cayley Gm) - cayleyMain Gm ρ
  have hab : a * ρ - ρ * a = (τ : ℂ) • (H * ρ - ρ * H) := by
    rw [ha, smul_mul_assoc, mul_smul_comm, smul_sub]
  have haa : a * a = ((τ : ℂ) * τ) • (H * H) := by
    rw [ha, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hbb : b * b = (τ : ℂ) • (V * V) := by
    rw [hb, smul_mul_assoc, mul_smul_comm, smul_smul, hssC]
  have haρa : a * ρ * a = ((τ : ℂ) * τ) • (H * ρ * H) := by
    rw [ha, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hbρb : b * ρ * b = (τ : ℂ) • (V * ρ * V) := by
    rw [hb, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hssC]
  have hid : annealedCayley τ H V ρ - ρ - (2 * (τ : ℂ)) • gksl H V ρ
      = (1 / 2 : ℂ) • (Rp + Rm)
        + ((τ : ℂ) ^ 2) • (-(2 : ℂ) • (H * H * ρ + ρ * (H * H)) + (4 : ℂ) • (H * ρ * H)) := by
    have hM := cayleyMain_add_sub a b ρ
    rw [← hgp, ← hgm] at hM
    have hA : annealedCayley τ H V ρ
        = (1 / 2 : ℂ) • (cayleyMain Gp ρ + cayleyMain Gm ρ) + (1 / 2 : ℂ) • (Rp + Rm) := by
      rw [annealedCayley]; module
    rw [hA, hM, hab, haa, hbb, haρa, hbρb, gksl]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [hid]
  set m := ‖H‖ + ‖V‖ with hmdef
  have hm0 : 0 ≤ m := by positivity
  have hρ0 : 0 ≤ ‖ρ‖ := norm_nonneg _
  have hst : τ ≤ st := by
    have h1 : st ≤ 1 := Real.sqrt_le_one.mpr hτ1
    nlinarith
  have hcube : (st * m) ^ 3 = m ^ 3 * (τ * st) := by
    have : st ^ 3 = τ * st := by rw [pow_succ, pow_two, hss]
    rw [mul_pow, this]; ring
  have hR : ‖(1 / 2 : ℂ) • (Rp + Rm)‖ ≤ 32 * m ^ 3 * ‖ρ‖ * (τ * st) := by
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hp3 : ‖Gp‖ ^ 3 ≤ (st * m) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hp 3
    have hm3 : ‖Gm‖ ^ 3 ≤ (st * m) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hm 3
    have h1 : ‖Rp + Rm‖ ≤ 32 * (st * m) ^ 3 * ‖ρ‖ + 32 * (st * m) ^ 3 * ‖ρ‖ := by
      refine (norm_add_le _ _).trans (add_le_add (ep.trans ?_) (em.trans ?_)) <;> gcongr
    rw [hcube] at h1
    nlinarith
  have hT : ‖((τ : ℂ) ^ 2) • (-(2 : ℂ) • (H * H * ρ + ρ * (H * H)) + (4 : ℂ) • (H * ρ * H))‖
      ≤ 8 * ‖H‖ ^ 2 * ‖ρ‖ * (τ * st) := by
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    have hHH : ‖H * H‖ ≤ ‖H‖ ^ 2 := by rw [sq]; exact norm_mul_le _ _
    have hX : ‖-(2 : ℂ) • (H * H * ρ + ρ * (H * H)) + (4 : ℂ) • (H * ρ * H)‖ ≤ 8 * ‖H‖ ^ 2 * ‖ρ‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num,
        show ‖(4 : ℂ)‖ = 4 by norm_num]
      have c1 : ‖H * H * ρ + ρ * (H * H)‖ ≤ ‖H‖ ^ 2 * ‖ρ‖ + ‖ρ‖ * ‖H‖ ^ 2 := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_mul_le _ _).trans (by gcongr)
        · exact (norm_mul_le _ _).trans (by gcongr)
      have c2 : ‖H * ρ * H‖ ≤ ‖H‖ * ‖ρ‖ * ‖H‖ := norm_mul3_le _ _ _
      nlinarith
    have hτ2 : τ ^ 2 ≤ τ * st := by rw [pow_two]; nlinarith
    calc τ ^ 2 * ‖-(2 : ℂ) • (H * H * ρ + ρ * (H * H)) + (4 : ℂ) • (H * ρ * H)‖
        ≤ (τ * st) * (8 * ‖H‖ ^ 2 * ‖ρ‖) := by
          gcongr
      _ = 8 * ‖H‖ ^ 2 * ‖ρ‖ * (τ * st) := by ring
  calc ‖(1 / 2 : ℂ) • (Rp + Rm)
        + ((τ : ℂ) ^ 2) • (-(2 : ℂ) • (H * H * ρ + ρ * (H * H)) + (4 : ℂ) • (H * ρ * H))‖
      ≤ 32 * m ^ 3 * ‖ρ‖ * (τ * st) + 8 * ‖H‖ ^ 2 * ‖ρ‖ * (τ * st) :=
        (norm_add_le _ _).trans (add_le_add hR hT)
    _ = (32 * m ^ 3 + 8 * ‖H‖ ^ 2) * ‖ρ‖ * (τ * st) := by ring

/-- **Exact even cancellation** (`H = 0`): every half-integer order cancels and
`‖Φ_τ ρ − ρ − 2τ · gksl 0 V ρ‖ ≤ 38 ‖V‖⁴ ‖ρ‖ τ²`. -/
theorem annealed_rademacher_cayley_even_cancellation {τ : ℝ} (hτ : 0 ≤ τ)
    {V : 𝓗 →L[ℂ] 𝓗} (hV : star V = V) (hsmall : Real.sqrt τ * ‖V‖ ≤ 1 / 2)
    (ρ : 𝓗 →L[ℂ] 𝓗) :
    ‖annealedCayley τ 0 V ρ - ρ - (2 * (τ : ℂ)) • gksl 0 V ρ‖ ≤ 38 * ‖V‖ ^ 4 * ‖ρ‖ * τ ^ 2 := by
  set st := Real.sqrt τ with hst_def
  have hss : st * st = τ := Real.mul_self_sqrt hτ
  have hssC : (st : ℂ) * (st : ℂ) = (τ : ℂ) := by exact_mod_cast hss
  set b : 𝓗 →L[ℂ] 𝓗 := (st : ℂ) • V with hb
  have hbs : star b = b := by rw [hb, star_ofReal_smul, hV]
  have hnb : ‖b‖ = st * ‖V‖ := norm_ofReal_smul (Real.sqrt_nonneg τ) V
  have hgp : gPlus τ 0 V = b := by
    show (τ : ℂ) • (0 : 𝓗 →L[ℂ] 𝓗) + (st : ℂ) • V = b
    rw [smul_zero, zero_add]
  have hgm : gMinus τ 0 V = -b := by
    show (τ : ℂ) • (0 : 𝓗 →L[ℂ] 𝓗) - (st : ℂ) • V = -b
    rw [smul_zero, zero_sub]
  have hbb : b * b = (τ : ℂ) • (V * V) := by
    rw [hb, smul_mul_assoc, mul_smul_comm, smul_smul, hssC]
  have hbρb : b * ρ * b = (τ : ℂ) • (V * ρ * V) := by
    rw [hb, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hssC]
  have hmain : ρ - (2 : ℂ) • (b * b * ρ + ρ * (b * b)) + (4 : ℂ) • (b * ρ * b)
      = ρ + (2 * (τ : ℂ)) • gksl 0 V ρ := by
    rw [hbb, hbρb, gksl]
    simp only [zero_mul, mul_zero, sub_self, smul_zero, neg_zero, zero_add, smul_mul_assoc,
      mul_smul_comm]
    module
  have h := cayley_conj_even_expansion b ρ hbs (by rw [hnb]; exact hsmall)
  have h4 : ‖b‖ ^ 4 = ‖V‖ ^ 4 * τ ^ 2 := by
    rw [hnb, mul_pow, show st ^ 4 = (st * st) ^ 2 by ring, hss]; ring
  rw [hmain, h4, show -b = gMinus τ 0 V from hgm.symm] at h
  rw [← hgp] at h
  have heq : annealedCayley τ 0 V ρ - ρ - (2 * (τ : ℂ)) • gksl 0 V ρ
      = annealedCayley τ 0 V ρ - (ρ + (2 * (τ : ℂ)) • gksl 0 V ρ) := by abel
  rw [heq, annealedCayley]
  calc _ ≤ 38 * (‖V‖ ^ 4 * τ ^ 2) * ‖ρ‖ := h
    _ = 38 * ‖V‖ ^ 4 * ‖ρ‖ * τ ^ 2 := by ring

/-- `τ √τ = τ^{3/2}` (real power), linking the remainder to the `O(τ^{3/2})` form. -/
theorem mul_sqrt_eq_rpow {τ : ℝ} (hτ : 0 < τ) : τ * Real.sqrt τ = τ ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hτ,
    Real.rpow_one]

end Cayley

/-! ## Part III. τ-quantization of `a(x)p²` -/

section TauQuantization

/-- **Exact Berezin–Shubin–Smolyanov τ-quantization law.** In any `ℂ`-algebra with
`[P, M_a] = −iħ M_{a'}` and `[P, M_{a'}] = −iħ M_{a''}`:
`(1−τ)² M_a P² + 2τ(1−τ) P M_a P + τ² P² M_a = P M_a P + ((2τ−1)(−iħ)) M_{a'} P − τ²ħ² M_{a''}`. -/
theorem berezin_shubin_tau_quantization_potential {A : Type*} [Ring A] [Algebra ℂ A]
    (P Ma Ma1 Ma2 : A) (ħ τ : ℂ)
    (h1 : P * Ma - Ma * P = (-(I * ħ)) • Ma1)
    (h2 : P * Ma1 - Ma1 * P = (-(I * ħ)) • Ma2) :
    ((1 - τ) ^ 2) • (Ma * P ^ 2) + (2 * τ * (1 - τ)) • (P * Ma * P) + (τ ^ 2) • (P ^ 2 * Ma)
      = P * Ma * P + ((2 * τ - 1) * (-(I * ħ))) • (Ma1 * P) - (τ ^ 2 * ħ ^ 2) • Ma2 := by
  set c : ℂ := -(I * ħ) with hc
  have e1 : P * Ma = Ma * P + c • Ma1 := by rw [← h1]; abel
  have e2 : P * Ma1 = Ma1 * P + c • Ma2 := by rw [← h2]; abel
  have k1 : P * Ma * P = Ma * P * P + c • (Ma1 * P) := by rw [e1, add_mul, smul_mul_assoc]
  have k2 : P ^ 2 * Ma = Ma * P * P + (2 * c) • (Ma1 * P) + (c * c) • Ma2 := by
    rw [sq, mul_assoc, e1, mul_add, ← mul_assoc, e1, add_mul, mul_smul_comm, e2,
      smul_mul_assoc, smul_add, smul_smul]
    module
  have k0 : Ma * P ^ 2 = Ma * P * P := by rw [sq, mul_assoc]
  have hcc : c * c = -(ħ ^ 2) := by rw [hc]; ring_nf; rw [I_sq]; ring
  rw [k0, k1, k2, hcc]
  module

/-- **Weyl point `τ = 1/2`**: the non-self-adjoint drift vanishes identically and only the Weyl
quantum potential `−(ħ²/4) M_{a''}` remains. -/
theorem weyl_quantization_potential {A : Type*} [Ring A] [Algebra ℂ A]
    (P Ma Ma1 Ma2 : A) (ħ : ℂ)
    (h1 : P * Ma - Ma * P = (-(I * ħ)) • Ma1)
    (h2 : P * Ma1 - Ma1 * P = (-(I * ħ)) • Ma2) :
    ((1 - 1 / 2 : ℂ) ^ 2) • (Ma * P ^ 2) + (2 * (1 / 2) * (1 - 1 / 2) : ℂ) • (P * Ma * P)
      + ((1 / 2 : ℂ) ^ 2) • (P ^ 2 * Ma)
      = P * Ma * P - (ħ ^ 2 / 4) • Ma2 := by
  rw [berezin_shubin_tau_quantization_potential P Ma Ma1 Ma2 ħ (1 / 2) h1 h2]
  module

open Polynomial in
/-- Momentum `P = −iħ d/dx` on `ℂ[X]`. -/
noncomputable def polyMomentum (ħ : ℂ) : Module.End ℂ ℂ[X] := (-(I * ħ)) • Polynomial.derivative

open Polynomial in
/-- Multiplication operator `M_a f = a f` on `ℂ[X]`. -/
noncomputable def polyMul (a : ℂ[X]) : Module.End ℂ ℂ[X] := LinearMap.mulLeft ℂ a

open Polynomial in
/-- The canonical commutation relation `[P, M_a] = −iħ M_{a'}` on `ℂ[X]`. -/
theorem polyMomentum_commutator (ħ : ℂ) (a : ℂ[X]) :
    polyMomentum ħ * polyMul a - polyMul a * polyMomentum ħ
      = (-(I * ħ)) • polyMul (Polynomial.derivative a) := by
  refine LinearMap.ext fun f => ?_
  simp only [polyMomentum, polyMul, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, Polynomial.derivative_mul, map_smul]
  rw [smul_add, add_sub_assoc, sub_self, add_zero]

open Polynomial in
/-- **Non-degenerate realisation** of the τ-quantization law on `ℂ[X]` with `P = −iħ d/dx`. -/
theorem berezin_shubin_tau_quantization_poly (ħ τ : ℂ) (a : ℂ[X]) :
    ((1 - τ) ^ 2) • (polyMul a * polyMomentum ħ ^ 2)
      + (2 * τ * (1 - τ)) • (polyMomentum ħ * polyMul a * polyMomentum ħ)
      + (τ ^ 2) • (polyMomentum ħ ^ 2 * polyMul a)
      = polyMomentum ħ * polyMul a * polyMomentum ħ
        + ((2 * τ - 1) * (-(I * ħ))) • (polyMul (Polynomial.derivative a) * polyMomentum ħ)
        - (τ ^ 2 * ħ ^ 2) • polyMul (Polynomial.derivative (Polynomial.derivative a)) :=
  berezin_shubin_tau_quantization_potential _ _ _ _ ħ τ (polyMomentum_commutator ħ a)
    (polyMomentum_commutator ħ _)

open Polynomial in
/-- The Weyl quantum potential is present: for `a = X²` and `ħ ≠ 0`,
`(ħ²/4) M_{a''} ≠ 0`. -/
theorem weyl_potential_ne_zero {ħ : ℂ} (hħ : ħ ≠ 0) :
    (ħ ^ 2 / 4) • polyMul (Polynomial.derivative (Polynomial.derivative (X ^ 2 : ℂ[X]))) ≠ 0 := by
  intro h
  have h1 := congrArg (fun T : Module.End ℂ ℂ[X] => T 1) h
  simp only [polyMul, LinearMap.smul_apply, LinearMap.mulLeft_apply, mul_one,
    LinearMap.zero_apply] at h1
  have hd : Polynomial.derivative (Polynomial.derivative (X ^ 2 : ℂ[X])) = C 2 := by
    simp only [Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add]
    norm_num
  rw [hd, Polynomial.smul_C, Polynomial.C_eq_zero, smul_eq_mul] at h1
  have : ħ ^ 2 / 4 * 2 ≠ 0 := by
    have := pow_ne_zero 2 hħ
    intro h0; apply this; linear_combination 2 * h0
  exact this h1

end TauQuantization

end ChernoffProductNotes.LindbladCayley

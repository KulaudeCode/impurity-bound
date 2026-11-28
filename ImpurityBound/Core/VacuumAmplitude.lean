import Mathlib
import ImpurityBound.Core.Setup
import ImpurityBound.Hilbert.Positivity
import ImpurityBound.Analysis.DirichletTestFunctions

/-!
# The vacuum amplitude: Eqs. (6), (7), (12), (15)–(17)

For a boundary flow `F : BoundaryFlow 𝒞` this file derives, from the hypotheses bundled in
`BulkCFT` and `BoundaryFlow` only:

* the closed-channel spectral representation of `‖e^{-πuD}|B_β⟩‖²` (`norm_sq_ψt`);
* positivity `z_B(β) > 0` and `a₀(u) > 0` ("Reflection positivity below gives `a₀(u) > 0` and
  hence `z_B(β) > 0`");
* Eq. (7): `a₀(u)² = e^{πcu/6} z_B(β)² / Z(L, β)`, `L = uβ`;
* `∂_u log a₀(u) = π ⟨D⟩_{ψ_u}`;
* the pressure bound `p ≥ -πc/(24L²)` from the quantum energy inequality (11), and Eq. (12):
  `⟨D⟩_{ψ_u} = c/12 - β²p/(2π) ≤ (c/12)(1 + 1/(4u²))`;
* Eqs. (15)–(16) in the form used in Sec. S4:
  `a₀(2/3) e^{I⁽³⁾(1/2)} ≥ [a₀(2/3)/a₀(1)]² e^{-2λℓ⟨D⟩_{ψ₁}}`;
* Eq. (17): `-log a₀(1) + πc/12 ≤ I⁽³⁾(1/2) + c`.
-/

open scoped InnerProductSpace ContDiff ComplexConjugate
open Real Filter Topology MeasureTheory

namespace ImpurityBound

namespace BulkCFT

variable (𝒞 : BulkCFT)

/-- Scaling dimensions are nonnegative (the vacuum has dimension `0`, all others `≥ Δ₁ > 0`). -/
theorem Δ_nonneg (i : 𝒞.ι) : 0 ≤ 𝒞.Δ i := by
  by_cases h : i = 𝒞.vac
  · rw [h, 𝒞.Δ_vac]
  · exact 𝒞.gap_pos.le.trans (𝒞.gap_le i h)

/-- The vacuum is a unit vector. -/
theorem norm_Ω : ‖𝒞.Ω‖ = 1 :=
  𝒞.basis.orthonormal.norm_eq_one 𝒞.vac

/-- The normalisation `P(|0⟩, |0⟩) = |0⟩`: filling both holes with vacua leaves a disk. -/
theorem P_vac_vac : 𝒞.P 𝒞.Ω 𝒞.Ω = 𝒞.Ω := by
  unfold Ω
  rw [𝒞.P_vac, expNegD_apply_eigen 𝒞.basis 𝒞.Δ_nonneg Geometry.ellStar_pos.le 𝒞.Δ_vac, 𝒞.U_vac,
    expNegD_apply_eigen 𝒞.basis 𝒞.Δ_nonneg (by positivity) 𝒞.Δ_vac]

end BulkCFT

namespace BoundaryFlow

variable {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞)

/-- Matrix elements of the closed-channel state at any `u > 0` in terms of those at `u = 1`. -/
theorem inner_basis_ψt {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (i : 𝒞.ι) :
    ⟪𝒞.basis i, F.ψt β u⟫_ℂ
      = ((Real.exp (-(π * (u - 1) * 𝒞.Δ i)) : ℝ) : ℂ) * ⟪𝒞.basis i, F.ψt β 1⟫_ℂ := by
  rcases le_total 1 u with h | h
  · have h1 := F.ψt_semigroup β 1 (u - 1) hβ one_pos (sub_nonneg.mpr h)
    rw [add_sub_cancel] at h1
    rw [h1, inner_basis_expNegD 𝒞.basis 𝒞.Δ_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr h))]
  · have h1 := F.ψt_semigroup β u (1 - u) hβ hu (sub_nonneg.mpr h)
    rw [add_sub_cancel] at h1
    rw [h1, inner_basis_expNegD 𝒞.basis 𝒞.Δ_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr h)),
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : -(π * (u - 1) * 𝒞.Δ i) + -(π * (1 - u) * 𝒞.Δ i) = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- The closed-channel spectral weights `|⟨i|B_β⟩|²` of the boundary state. -/
noncomputable def weight (β : ℝ) (i : 𝒞.ι) : ℝ :=
  Real.exp (2 * π * 𝒞.Δ i) * ‖⟪𝒞.basis i, F.ψt β 1⟫_ℂ‖ ^ 2

theorem weight_nonneg (β : ℝ) (i : 𝒞.ι) : 0 ≤ F.weight β i := by
  unfold weight
  positivity

/-- The vacuum weight is `z_B(β)²`. -/
theorem weight_vac (β : ℝ) : F.weight β 𝒞.vac = F.zB β ^ 2 := by
  rw [weight, 𝒞.Δ_vac, mul_zero, Real.exp_zero, one_mul, zB]

/-- The spectral weights of `e^{-πuD}|B_β⟩`:
`|⟨i|e^{-πuD}|B_β⟩|² = |⟨i|B_β⟩|² e^{-2πuΔᵢ}`. -/
theorem weight_mul_exp {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (i : 𝒞.ι) :
    F.weight β i * Real.exp (-(2 * π * u * 𝒞.Δ i)) = ‖⟪𝒞.basis i, F.ψt β u⟫_ℂ‖ ^ 2 := by
  rw [F.inner_basis_ψt hβ hu, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    weight, sq (Real.exp _), ← Real.exp_add, mul_right_comm, ← Real.exp_add]
  congr 2
  ring

/-- The Laplace sums of the weights converge for every `t > 0`. -/
theorem summable_weight {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    Summable (fun i => F.weight β i * Real.exp (-(t * 𝒞.Δ i))) := by
  have hu : 0 < t / (2 * π) := by positivity
  refine (hasSum_norm_sq_inner 𝒞.basis (F.ψt β (t / (2 * π)))).summable.congr fun i => ?_
  rw [← F.weight_mul_exp hβ hu]
  congr 3
  field_simp

/-- `‖e^{-πuD}|B_β⟩‖² = ∑ᵢ |⟨i|B_β⟩|² e^{-2πuΔᵢ}`. -/
theorem norm_sq_ψt {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ‖F.ψt β u‖ ^ 2 = laplaceSum (F.weight β) 𝒞.Δ (2 * π * u) := by
  rw [norm_sq_eq_tsum_inner 𝒞.basis, laplaceSum]
  exact tsum_congr fun i => (F.weight_mul_exp hβ hu i).symm

/-- `⟨e^{-πuD}B_β| D |e^{-πuD}B_β⟩ = ∑ᵢ Δᵢ |⟨i|B_β⟩|² e^{-2πuΔᵢ}`. -/
theorem energy_ψt {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    𝒞.energy (F.ψt β u) = laplaceMoment (F.weight β) 𝒞.Δ 1 (2 * π * u) := by
  rw [BulkCFT.energy, laplaceMoment]
  refine tsum_congr fun i => ?_
  rw [← F.weight_mul_exp hβ hu, pow_one]
  ring

/-- Eq. (6): `Z(L, β) = e^{πcL/(6β)} ‖e^{-πLD/β}|B_β⟩‖²`. -/
theorem eq6 {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    F.Zstrip L β = Real.exp (π * 𝒞.c * L / (6 * β)) * ‖F.ψt β (L / β)‖ ^ 2 :=
  F.open_closed L β hL hβ

theorem Zstrip_pos {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) : 0 < F.Zstrip L β := by
  obtain ⟨n₀⟩ := F.κ_nonempty L
  exact (F.summable_gibbs L β hL hβ).tsum_pos (fun n => (Real.exp_pos _).le) n₀ (Real.exp_pos _)

theorem norm_ψt_pos {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) : 0 < ‖F.ψt β u‖ := by
  have hL : 0 < u * β := mul_pos hu hβ
  have h := F.eq6 hL hβ
  rw [mul_div_assoc, mul_div_cancel_right₀ u hβ.ne'] at h
  have hZ := F.Zstrip_pos hL hβ
  rw [h] at hZ
  rcases (norm_nonneg (F.ψt β u)).eq_or_lt with h0 | h0
  · rw [← h0] at hZ
    simp at hZ
  · exact h0

/-- `⟨0|e^{-πuD}|B_β⟩ = z_B(β)` for every `u > 0`: the vacuum amplitude of the boundary state is
real, nonnegative and independent of `u`. -/
theorem inner_vac_ψt {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ⟪𝒞.Ω, F.ψt β u⟫_ℂ = ((F.zB β : ℝ) : ℂ) := by
  obtain ⟨hre, him⟩ := F.rp β u hβ hu 𝒞.Ω
  have hΘ : 𝒞.Θ 𝒞.Ω = 𝒞.Ω := 𝒞.Θ_vac
  rw [hΘ, 𝒞.P_vac_vac] at hre him
  have hnorm : ‖⟪𝒞.Ω, F.ψt β u⟫_ℂ‖ = F.zB β := by
    have h := F.inner_basis_ψt hβ hu 𝒞.vac
    rw [𝒞.Δ_vac, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h
    rw [BulkCFT.Ω, h, zB]
  rw [← inner_conj_symm]
  have hz : ⟪F.ψt β u, 𝒞.Ω⟫_ℂ = (((⟪F.ψt β u, 𝒞.Ω⟫_ℂ).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [him]
  rw [← hnorm, ← norm_inner_symm, hz, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg]
  simpa using hre

/-- Eqs. (15)–(16), unnormalised form (Sec. S4): reflection positivity + Cauchy–Schwarz, the
vacuum-filled annulus `e^{-πD/3} U e^{-ℓD}`, Jensen's inequality for the spectral measure of `D`,
and the Möbius covariance (S2). -/
theorem rp_jensen {β : ℝ} (hβ : 0 < β) :
    ‖F.ψt β 1‖ ^ 2 * Real.exp (-(2 * Geometry.ellStar * (Geometry.lamStar * F.meanD β 1)))
      ≤ F.zB β * Real.exp 𝒞.I3 * ‖F.ψt β (2 / 3)‖ := by
  have hΔ := 𝒞.Δ_nonneg
  have hℓ : 0 ≤ Geometry.ellStar := Geometry.ellStar_pos.le
  have hπ3 : (0 : ℝ) ≤ π / 3 := by positivity
  have h23 : (0 : ℝ) < 2 / 3 := by norm_num
  -- the transfer operator of the vacuum-filled annulus
  set A : 𝒞.H →L[ℂ] 𝒞.H :=
    (expNegD 𝒞.basis 𝒞.Δ (π / 3)).comp
      ((𝒞.U : 𝒞.H →L[ℂ] 𝒞.H).comp (expNegD 𝒞.basis 𝒞.Δ Geometry.ellStar)) with hA
  have hAΩ : A 𝒞.Ω = 𝒞.Ω := by
    have h := 𝒞.P_vac_vac
    rw [BulkCFT.Ω, 𝒞.P_vac] at h
    exact h
  obtain ⟨-, -, hbound⟩ := reflection_positivity_bound 𝒞.Ω (F.ψt β (2 / 3)) 𝒞.norm_Ω 𝒞.Θ
    𝒞.Θ_vac 𝒞.P (Real.exp 𝒞.I3) 𝒞.P_bound A (fun v => 𝒞.P_vac v) hAΩ (F.rp β (2 / 3) hβ h23)
  -- `e^{-πD/3} ψ̃_{2/3} = ψ̃₁`
  have hsemi : expNegD 𝒞.basis 𝒞.Δ (π / 3) (F.ψt β (2 / 3)) = F.ψt β 1 := by
    have h := F.ψt_semigroup β (2 / 3) (1 / 3) hβ h23 (by norm_num)
    rw [show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, show π * (1 / 3) = π / 3 by ring] at h
    exact h.symm
  -- `A† ψ̃_{2/3} = e^{-ℓD} U† ψ̃₁`
  have hadj : ContinuousLinearMap.adjoint A (F.ψt β (2 / 3))
      = expNegD 𝒞.basis 𝒞.Δ Geometry.ellStar (𝒞.U.symm (F.ψt β 1)) := by
    refine ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hA, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, inner_expNegD_left 𝒞.basis hΔ hπ3, hsemi,
      ← inner_expNegD_left 𝒞.basis hΔ hℓ]
    rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_coe]
    conv_rhs => rw [← 𝒞.U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  -- the vacuum entry of the form is `z_B(β)`
  have hvac : (⟪F.ψt β (2 / 3), 𝒞.Ω⟫_ℂ).re = F.zB β := by
    rw [← inner_conj_symm, F.inner_vac_ψt hβ h23, Complex.conj_ofReal, Complex.ofReal_re]
  rw [hadj, hvac] at hbound
  -- Jensen for the spectral measure of `D` in `φ = U† ψ̃₁`, and Möbius covariance
  have hnorm : ‖𝒞.U.symm (F.ψt β 1)‖ = ‖F.ψt β 1‖ := LinearIsometryEquiv.norm_map _ _
  have hφ : 𝒞.U.symm (F.ψt β 1) ≠ 0 := by
    rw [← norm_pos_iff, hnorm]
    exact F.norm_ψt_pos hβ one_pos
  have hmob := F.mobius β 1 hβ one_pos
  have hjen := jensen_spectral 𝒞.basis 𝒞.Δ hΔ (𝒞.U.symm (F.ψt β 1)) hφ Geometry.ellStar hℓ
    hmob.summable
  rw [← norm_sq_expNegD_eq_tsum 𝒞.basis hΔ hℓ, hmob.tsum_eq, hnorm] at hjen
  refine le_trans (le_of_eq ?_) (hjen.trans hbound)
  rw [meanD, BulkCFT.energy, mul_div_assoc, mul_assoc]

/-- "Reflection positivity gives `a₀(u) > 0` and hence `z_B(β) > 0`." -/
theorem zB_pos {β : ℝ} (hβ : 0 < β) : 0 < F.zB β := by
  have h := F.rp_jensen hβ
  have hpos : 0 < ‖F.ψt β 1‖ ^ 2
      * Real.exp (-(2 * Geometry.ellStar * (Geometry.lamStar * F.meanD β 1))) :=
    mul_pos (pow_pos (F.norm_ψt_pos hβ one_pos) 2) (Real.exp_pos _)
  have h0 : 0 ≤ F.zB β := norm_nonneg _
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul] at h
    exact absurd (hpos.trans_le h) (lt_irrefl 0)
  · exact h0

theorem a0_pos {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) : 0 < F.a0 β u :=
  div_pos (F.zB_pos hβ) (F.norm_ψt_pos hβ hu)

/-- The vacuum amplitude of a unit vector is at most one. -/
theorem a0_le_one {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) : F.a0 β u ≤ 1 := by
  rw [a0, div_le_one (F.norm_ψt_pos hβ hu)]
  have h := norm_inner_le_norm (𝕜 := ℂ) 𝒞.Ω (F.ψt β u)
  rw [F.inner_vac_ψt hβ hu, 𝒞.norm_Ω, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (F.zB_pos hβ)] at h
  exact h

/-- Eq. (7): `|a₀(u)|² = e^{πcu/6} |z_B(β)|² / Z(L, β)` with `L = uβ`. -/
theorem eq7 {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    F.a0 β u ^ 2 = Real.exp (π * 𝒞.c * u / 6) * F.zB β ^ 2 / F.Zstrip (u * β) β := by
  have hL : 0 < u * β := mul_pos hu hβ
  have hn := (F.norm_ψt_pos hβ hu).ne'
  rw [F.eq6 hL hβ, mul_div_assoc, mul_div_cancel_right₀ u hβ.ne', a0, div_pow,
    show π * 𝒞.c * (u * β) / (6 * β) = π * 𝒞.c * u / 6 by field_simp]
  field_simp

/-- `e^{-πD/3}|ψ_{2/3}⟩ = [a₀(2/3)/a₀(1)] |ψ₁⟩`, as a statement about norms:
`‖ψ̃₁‖ / ‖ψ̃_{2/3}‖ = a₀(2/3)/a₀(1)`. -/
theorem norm_ratio_eq {β : ℝ} (hβ : 0 < β) :
    ‖F.ψt β 1‖ / ‖F.ψt β (2 / 3)‖ = F.a0 β (2 / 3) / F.a0 β 1 := by
  have h1 := (F.norm_ψt_pos hβ one_pos).ne'
  have h2 := (F.norm_ψt_pos hβ (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  have hz := (F.zB_pos hβ).ne'
  rw [a0, a0]
  field_simp

theorem meanD_nonneg {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) : 0 ≤ F.meanD β u := by
  exact div_nonneg (tsum_nonneg fun i => mul_nonneg (𝒞.Δ_nonneg i) (by positivity))
    (pow_pos (F.norm_ψt_pos hβ hu) 2).le

/-- `∂_u log a₀(u) = π ⟨D⟩_{ψ_u}`. -/
theorem hasDerivAt_log_a0 {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasDerivAt (fun v => Real.log (F.a0 β v)) (π * F.meanD β u) u := by
  have hw := F.weight_nonneg β
  have hS : ∀ t, 0 < t → Summable (fun i => F.weight β i * Real.exp (-(t * 𝒞.Δ i))) :=
    fun t ht => F.summable_weight hβ ht
  have hne : ∃ i, 0 < F.weight β i :=
    ⟨𝒞.vac, by rw [F.weight_vac]; exact pow_pos (F.zB_pos hβ) 2⟩
  have h2πu : 0 < 2 * π * u := by positivity
  have h1 := hasDerivAt_log_laplaceSum hw hS hne h2πu
  have h2 : HasDerivAt (fun v : ℝ => 2 * π * v) (2 * π) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * π)
  have h3 := (((h1.comp u h2).const_mul (1 / 2 : ℝ)).const_sub (Real.log (F.zB β)))
  have h4 : (fun v => Real.log (F.a0 β v)) =ᶠ[𝓝 u]
      fun v => Real.log (F.zB β)
        - 1 / 2 * ((fun b => Real.log (laplaceSum (F.weight β) 𝒞.Δ b)) ∘ fun v => 2 * π * v) v := by
    filter_upwards [lt_mem_nhds hu] with v hv
    have hn := F.norm_ψt_pos hβ hv
    rw [Function.comp_apply, ← F.norm_sq_ψt hβ hv, Real.log_pow, a0,
      Real.log_div (F.zB_pos hβ).ne' hn.ne']
    push_cast
    ring
  refine (h3.congr_of_eventuallyEq h4).congr_deriv ?_
  rw [meanD, F.energy_ψt hβ hu, F.norm_sq_ψt hβ hu]
  ring

/-- Eq. (12), first equality: `⟨D⟩_{ψ_u} = c/12 - β²p/(2π)`. -/
theorem meanD_eq_pressure {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    F.meanD β u = 𝒞.c / 12 - β ^ 2 * F.pressure (u * β) β / (2 * π) := by
  have hw := F.weight_nonneg β
  have hS : ∀ t, 0 < t → Summable (fun i => F.weight β i * Real.exp (-(t * 𝒞.Δ i))) :=
    fun t ht => F.summable_weight hβ ht
  have hne : ∃ i, 0 < F.weight β i :=
    ⟨𝒞.vac, by rw [F.weight_vac]; exact pow_pos (F.zB_pos hβ) 2⟩
  have hL : 0 < u * β := mul_pos hu hβ
  have hLβ : u * β / β = u := mul_div_cancel_right₀ u hβ.ne'
  have h2πu : 0 < 2 * π * (u * β / β) := by rw [hLβ]; positivity
  have h1 := hasDerivAt_log_laplaceSum hw hS hne h2πu
  have h2 : HasDerivAt (fun L' : ℝ => 2 * π * (L' / β)) (2 * π * (1 / β)) (u * β) := by
    simpa using ((hasDerivAt_id (u * β)).div_const β).const_mul (2 * π)
  have h3 : HasDerivAt (fun L' : ℝ => π * 𝒞.c * L' / (6 * β)) (π * 𝒞.c / (6 * β)) (u * β) := by
    have := ((hasDerivAt_id (u * β)).const_mul (π * 𝒞.c)).div_const (6 * β)
    simpa using this
  have h4 := h3.add (h1.comp (u * β) h2)
  have h5 : (fun L' : ℝ => Real.log (F.Zstrip L' β)) =ᶠ[𝓝 (u * β)]
      fun L' => π * 𝒞.c * L' / (6 * β)
        + ((fun b => Real.log (laplaceSum (F.weight β) 𝒞.Δ b)) ∘
            fun L' => 2 * π * (L' / β)) L' := by
    filter_upwards [lt_mem_nhds hL] with L' hL'
    have hv : 0 < L' / β := div_pos hL' hβ
    have hn := F.norm_ψt_pos hβ hv
    rw [Function.comp_apply, ← F.norm_sq_ψt hβ hv, F.eq6 hL' hβ,
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hn 2).ne', Real.log_exp]
  have h6 := (h4.congr_of_eventuallyEq h5).deriv
  rw [pressure, h6, hLβ, meanD, F.energy_ψt hβ hu, F.norm_sq_ψt hβ hu]
  have hπ := Real.pi_pos.ne'
  have hβ' := hβ.ne'
  field_simp
  ring

/-- The pressure bound `p ≥ -(2c/(12π)) (π/(2L))² = -πc/(24L²)` from the chiral quantum energy
inequality (11) and the lowest Dirichlet eigenvalue `π²/(2L)²`. -/
theorem pressure_ge {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    -(π * 𝒞.c / (24 * L ^ 2)) ≤ F.pressure L β := by
  obtain ⟨τp, τm, hsum, hp, hm⟩ := F.qei L β hL hβ
  exact pressure_lower_bound 𝒞.c_nonneg hL hsum.symm hp hm

/-- Eq. (12): `⟨D⟩_{ψ_u} ≤ (c/12)(1 + 1/(4u²))`. -/
theorem meanD_le {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    F.meanD β u ≤ 𝒞.c / 12 * (1 + 1 / (4 * u ^ 2)) := by
  have hL : 0 < u * β := mul_pos hu hβ
  have hp := F.pressure_ge hL hβ
  rw [F.meanD_eq_pressure hβ hu]
  have hπ := Real.pi_pos
  have h1 : β ^ 2 * (-(π * 𝒞.c / (24 * (u * β) ^ 2))) / (2 * π)
      ≤ β ^ 2 * F.pressure (u * β) β / (2 * π) := by
    gcongr
  have h2 : β ^ 2 * (-(π * 𝒞.c / (24 * (u * β) ^ 2))) / (2 * π)
      = -(𝒞.c / 12 * (1 / (4 * u ^ 2))) := by
    have hβ' := hβ.ne'
    have hu' := hu.ne'
    have hπ' := hπ.ne'
    field_simp
    ring
  rw [h2] at h1
  linarith

/-- Eq. (16) in the form displayed in Sec. S4:
`a₀(2/3) e^{I⁽³⁾(1/2)} ≥ [a₀(2/3)/a₀(1)]² e^{-2λℓ⟨D⟩_{ψ₁}}`. -/
theorem eq16 {β : ℝ} (hβ : 0 < β) :
    (F.a0 β (2 / 3) / F.a0 β 1) ^ 2
        * Real.exp (-(2 * Geometry.lamStar * Geometry.ellStar * F.meanD β 1))
      ≤ F.a0 β (2 / 3) * Real.exp 𝒞.I3 := by
  have h := F.rp_jensen hβ
  have hn := F.norm_ψt_pos hβ (by norm_num : (0 : ℝ) < 2 / 3)
  rw [← F.norm_ratio_eq hβ, a0,
    show 2 * Geometry.lamStar * Geometry.ellStar * F.meanD β 1
      = 2 * Geometry.ellStar * (Geometry.lamStar * F.meanD β 1) by ring]
  have h' := div_le_div_of_nonneg_right h (pow_pos hn 2).le
  refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_))
  · field_simp
  · field_simp

/-- `π ∫_{2/3}^1 ⟨D⟩_{ψ_v} dv ≤ 11πc/288`, in integrated form:
`log a₀(1) - log a₀(2/3) ≤ 11πc/288`. -/
theorem log_a0_sub_le {β : ℝ} (hβ : 0 < β) :
    Real.log (F.a0 β 1) - Real.log (F.a0 β (2 / 3)) ≤ 11 * π * 𝒞.c / 288 := by
  -- `g(v) = log a₀(v) - (πc/12)(v - 1/(4v))` is antitone on `[2/3, 1]`
  set g : ℝ → ℝ := fun v => Real.log (F.a0 β v) - π * 𝒞.c / 12 * (v - 1 / (4 * v)) with hg
  have hderiv : ∀ v : ℝ, 0 < v →
      HasDerivAt g (π * F.meanD β v - π * 𝒞.c / 12 * (1 + 1 / (4 * v ^ 2))) v := by
    intro v hv
    have hv0 : v ≠ 0 := hv.ne'
    have h1 : HasDerivAt (fun v : ℝ => 4 * v) 4 v := by
      simpa using (hasDerivAt_id v).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun v : ℝ => v - 1 / (4 * v)) (1 + 1 / (4 * v ^ 2)) v := by
      have h := (hasDerivAt_id' v).sub ((hasDerivAt_const v (1 : ℝ)).div h1 (by positivity))
      convert h using 1
      field_simp
      ring
    exact (F.hasDerivAt_log_a0 hβ hv).sub (h2.const_mul (π * 𝒞.c / 12))
  have hpos : ∀ v ∈ Set.Icc (2 / 3 : ℝ) 1, (0 : ℝ) < v := fun v hv => by linarith [hv.1]
  have hanti : AntitoneOn g (Set.Icc (2 / 3 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun v hv => (hderiv v (hpos v hv)).continuousAt.continuousWithinAt)
      (fun v hv => (hderiv v (hpos v (interior_subset hv))).differentiableAt.differentiableWithinAt)
      (fun v hv => ?_)
    have hv0 := hpos v (interior_subset hv)
    rw [(hderiv v hv0).deriv]
    have h := F.meanD_le hβ hv0
    have hπ := Real.pi_pos
    nlinarith
  have h := hanti (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (by norm_num : (2 / 3 : ℝ) ≤ 1)
  simp only [hg] at h
  have e : π * 𝒞.c / 12 * (1 - 1 / (4 * 1)) - π * 𝒞.c / 12 * (2 / 3 - 1 / (4 * (2 / 3)))
      = 11 * π * 𝒞.c / 288 := by ring
  linarith

/-- The displayed inequality before Eq. (S4):
`-log a₀(1) ≤ I⁽³⁾(1/2) + π∫_{2/3}^1⟨D⟩ + 2λℓ⟨D⟩_{ψ₁}`, with the pressure bounds inserted. -/
theorem neg_log_a0_le {β : ℝ} (hβ : 0 < β) :
    -Real.log (F.a0 β 1)
      ≤ 𝒞.I3 + 11 * π * 𝒞.c / 288 + 2 * Geometry.lamStar * Geometry.ellStar * (5 * 𝒞.c / 48) := by
  have h23 : (0 : ℝ) < 2 / 3 := by norm_num
  have ha1 := F.a0_pos hβ one_pos
  have ha2 := F.a0_pos hβ h23
  have h16 := F.eq16 hβ
  -- take logarithms in Eq. (16)
  have hlog := Real.log_le_log (by positivity) h16
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    Real.log_div ha2.ne' ha1.ne', Real.log_mul ha2.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  push_cast at hlog
  have hint := F.log_a0_sub_le hβ
  have hD := F.meanD_le hβ one_pos
  have hD' : F.meanD β 1 ≤ 5 * 𝒞.c / 48 := by
    refine hD.trans (le_of_eq ?_)
    ring
  have hlam : 0 ≤ 2 * Geometry.lamStar * Geometry.ellStar :=
    mul_nonneg (mul_nonneg zero_le_two Geometry.lamStar_pos.le) Geometry.ellStar_pos.le
  have hmul := mul_le_mul_of_nonneg_left hD' hlam
  linarith

/-- Eq. (17): `-log a₀(1) + πc/12 ≤ I⁽³⁾(1/2) + c`. -/
theorem eq17 {β : ℝ} (hβ : 0 < β) :
    -Real.log (F.a0 β 1) + π * 𝒞.c / 12 ≤ 𝒞.I3 + 𝒞.c := by
  have h := F.neg_log_a0_le hβ
  have hc := 𝒞.c_nonneg
  have hcoef := mul_le_mul_of_nonneg_left Geometry.coefficient_lt_one.le hc
  linarith

end BoundaryFlow

end ImpurityBound

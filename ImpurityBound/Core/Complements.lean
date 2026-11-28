import Mathlib
import ImpurityBound.Core.LowTemperature

/-!
# Complements to the main bound: arbitrary aspect ratio, energy shifts, and `c = 0`

This file collects statements of the paper
*Bulk Entanglement Bounds Quantum Impurity Entropy from Below*
that the main development (`Core/VacuumAmplitude.lean`, `Core/MainBound.lean`,
`Core/LowTemperature.lean`) uses only in a special case or leaves implicit.  They were found by
the final audit of the formalization.  Everything is proved for an arbitrary boundary flow
`F : BoundaryFlow 𝒞`; no hypothesis is added to those of `Core/Setup.lean`.

## 1. Eqs. (15)–(16) at every aspect ratio (page 3)

> "Maximizing the left-hand side of Eq. (15) over unit `v` and applying Jensen's inequality to the
> spectral measure of `D` gives
> `a₀(u) ‖P‖_HS ≥ ‖r^D U†ψ_u‖² ≥ r^{2⟨D⟩_{U†ψ_u}} > 0`.  (16)
> By rotation invariance, `⟨D⟩_{U†ψ_u} = λ⟨D⟩_{ψ_u}`, with `λ` fixed by the location of the hole
> [Eq. (S2)].  At any fixed `u`, the pressure estimate (12) therefore bounds the exponent
> uniformly in `B` and `T`.  Together with Eqs. (10) and (14), this already excludes an infinite
> entropy loss."

The main development proves Eq. (16) only for the strip state `ψ_{2/3}` (`rp_jensen`, `eq16`),
which is the choice made in Sec. S4 to get the coefficient of `c` below one.  Here:

* `rp_cauchy_schwarz_general`, `jensen_mobius`, `rp_jensen_general`, `eq16_general` —
  Eqs. (15)–(16) (the two inequalities of Eq. (16) separately, and combined) for the strip state
  `ψ_u` of *every* aspect ratio `u > 0`.  The transfer operator of the vacuum-filled annulus is
  the one fixed in `BulkCFT.P_vac`, i.e. the factorised form `e^{-πD/3} U e^{-ℓD}` of Sec. S4, so
  (exactly as in the display before Eq. (S4)) the Jensen bound is evaluated in the state
  `ψ_{u+1/3}`: `a₀(u) e^{I⁽³⁾(1/2)} ≥ [a₀(u)/a₀(u+1/3)]² e^{-2λℓ⟨D⟩_{ψ_{u+1/3}}}`.
* `log_a0_sub_le_general` — `log a₀(v) - log a₀(u) = π ∫_u^v ⟨D⟩_{ψ_w} dw
  ≤ (πc/12) ∫_u^v (1 + 1/(4w²)) dw` for all `0 < u ≤ v` (pressure estimate (12)).
* `aspectK` — the explicit coefficient
  `K(u) = π(u+1/3)/12 + (π/12)(1/3 + 1/(4u) - 1/(4(u+1/3))) + (λℓ/6)(1 + 1/(4(u+1/3)²))`:
  Casimir term of Eq. (10) at aspect ratio `u + 1/3`, integrated pressure bound on
  `[u, u + 1/3]` (`aspectK_eq_integral`), and Jensen exponent `2λℓ⟨D⟩_{ψ_{u+1/3}}`.
* `eq17_general`, `a0_ge_of_aspect_ratio` — the analogue of Eq. (17) at every `u > 0`:
  `-log a₀(u+1/3) + πc(u+1/3)/12 ≤ I⁽³⁾(1/2) + c K(u)`; the vacuum amplitude is bounded below
  "uniformly in `B` and `T`".
* `sB_ge_of_aspect_ratio` — **`s_B(T) ≥ -I⁽³⁾(1/2) - c K(u)` for every `T > 0` and every
  `u > 0`**: "this already excludes an infinite entropy loss" (`s0_ge_of_aspect_ratio`,
  `entropy_loss_le_of_aspect_ratio`).
* Consistency with the main bound: `aspectK_two_thirds : K(2/3) = 35π/288 + 5λℓ/24` is exactly
  the coefficient of Eq. (S4) (`Geometry.coefficient_assembly`), which is `< 1`
  (`aspectK_two_thirds_lt_one`, from `Geometry.coefficient_lt_one`).  Hence
  `sB_ge_of_aspect_ratio` at `u = 2/3` is the sharp form `sB_ge_two_thirds` of the first line of
  Eq. (3), and implies `main_bound` because `c ≥ 0` (`main_bound_of_aspect_ratio`).

## 2. Shifts of the boundary energy (pages 1–2)

> "A constant shift of the boundary energy drops out of `s_B`."  (sentence after Eq. (8))

* `sB_eq_of_zB_shift` — two boundary flows whose boundary partition functions differ by a
  Boltzmann factor `e^{-βe}` have the same boundary entropy at every temperature
  (`FB_eq_of_zB_shift`: their free energies differ by the constant `e`).
* `sB_of_conformal_shift`, `conformal_boundary_bound_shift` — "For a conformal boundary it gives
  `g_B ≥ exp[-I⁽³⁾(1/2) - c]`", for a conformal boundary with an arbitrary boundary energy:
  `z_B(β) = g e^{-βe}` implies `s_B = log g` and `g ≥ exp(-I⁽³⁾(1/2) - c)`.
  (`MainBound.lean` has the case `e = 0`.)

## 3. The case `c = 0` (audit of the trust boundary)

* `ψt_eq_vac_of_c_eq_zero` — if `c = 0`, the hypotheses force the closed-channel state to be
  proportional to the vacuum, `e^{-πuD}|B_β⟩ = z_B(β)|0⟩`: by the pressure estimate (12),
  `0 ≤ ⟨D⟩_{ψ_u} ≤ (c/12)(1 + 1/(4u²)) = 0`, and the vacuum is the only state of dimension
  zero.  Consequently `a₀(u) = 1` and `Z(L, β) = z_B(β)²` does not depend on `L`
  (`a0_eq_one_of_c_eq_zero`, `Zstrip_eq_of_c_eq_zero`).  So every `c = 0` inhabitant of
  `BoundaryFlow` (such as `Model/Trivial.lean`) is necessarily degenerate; non-degenerate
  consistency of the hypotheses needs a model with `c > 0`.
-/

open scoped InnerProductSpace ContDiff ComplexConjugate
open Real Filter Topology MeasureTheory

namespace ImpurityBound

namespace BoundaryFlow

variable {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞)

/-! ### Eqs. (15)–(16) at an arbitrary aspect ratio -/

/-- **Eq. (15) maximised over `v`: the first inequality of Eq. (16), for every aspect ratio.**

"For unit `v`, Cauchy–Schwarz gives `|⟨ψ_u|P(|0⟩, v)⟩|² ≤ a₀(u) ‖P‖_HS`.  Filling one hole with the
vacuum leaves an annulus.  In suitable disk coordinates its transfer operator is
`P(|0⟩, v) = U r^D v` […].  Maximizing the left-hand side of Eq. (15) over unit `v` […] gives
`a₀(u) ‖P‖_HS ≥ ‖r^D U†ψ_u‖²`."

Unnormalised form, for the strip state `ψ̃_u = e^{-πuD}|B_β⟩` of any aspect ratio `u > 0`:
reflection positivity (`F.rp`) and Cauchy–Schwarz give `‖A†ψ̃_u‖² ≤ z_B e^{I⁽³⁾(1/2)} ‖ψ̃_u‖` for
the transfer operator `A = e^{-πD/3} U e^{-ℓD}` of the vacuum-filled annulus (`BulkCFT.P_vac`,
Sec. S4), and `A†ψ̃_u = e^{-ℓD} U† e^{-πD/3} ψ̃_u = e^{-ℓD} U†ψ̃_{u+1/3}`. -/
theorem rp_cauchy_schwarz_general {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ‖expNegD 𝒞.basis 𝒞.Δ Geometry.ellStar (𝒞.U.symm (F.ψt β (u + 1 / 3)))‖ ^ 2
      ≤ F.zB β * Real.exp 𝒞.I3 * ‖F.ψt β u‖ := by
  have hΔ := 𝒞.Δ_nonneg
  have hℓ : 0 ≤ Geometry.ellStar := Geometry.ellStar_pos.le
  have hπ3 : (0 : ℝ) ≤ π / 3 := by positivity
  -- the transfer operator of the vacuum-filled annulus
  set A : 𝒞.H →L[ℂ] 𝒞.H :=
    (expNegD 𝒞.basis 𝒞.Δ (π / 3)).comp
      ((𝒞.U : 𝒞.H →L[ℂ] 𝒞.H).comp (expNegD 𝒞.basis 𝒞.Δ Geometry.ellStar)) with hA
  have hAΩ : A 𝒞.Ω = 𝒞.Ω := by
    have h := 𝒞.P_vac_vac
    rw [BulkCFT.Ω, 𝒞.P_vac] at h
    exact h
  obtain ⟨-, -, hbound⟩ := reflection_positivity_bound 𝒞.Ω (F.ψt β u) 𝒞.norm_Ω 𝒞.Θ
    𝒞.Θ_vac 𝒞.P (Real.exp 𝒞.I3) 𝒞.P_bound A (fun v => 𝒞.P_vac v) hAΩ (F.rp β u hβ hu)
  -- `e^{-πD/3} ψ̃_u = ψ̃_{u+1/3}`
  have hsemi : expNegD 𝒞.basis 𝒞.Δ (π / 3) (F.ψt β u) = F.ψt β (u + 1 / 3) := by
    have h := F.ψt_semigroup β u (1 / 3) hβ hu (by norm_num)
    rw [show π * (1 / 3) = π / 3 by ring] at h
    exact h.symm
  -- `A† ψ̃_u = e^{-ℓD} U† ψ̃_{u+1/3}`
  have hadj : ContinuousLinearMap.adjoint A (F.ψt β u)
      = expNegD 𝒞.basis 𝒞.Δ Geometry.ellStar (𝒞.U.symm (F.ψt β (u + 1 / 3))) := by
    refine ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hA, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, inner_expNegD_left 𝒞.basis hΔ hπ3, hsemi,
      ← inner_expNegD_left 𝒞.basis hΔ hℓ]
    rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_coe]
    conv_rhs => rw [← 𝒞.U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  -- the vacuum entry of the form is `z_B(β)`
  have hvac : (⟪F.ψt β u, 𝒞.Ω⟫_ℂ).re = F.zB β := by
    rw [← inner_conj_symm, F.inner_vac_ψt hβ hu, Complex.conj_ofReal, Complex.ofReal_re]
  rw [hadj, hvac] at hbound
  exact hbound

/-- **The second inequality of Eq. (16), with Eq. (S2), for every aspect ratio.**

"[…] applying Jensen's inequality to the spectral measure of `D` gives
`‖r^D U†ψ_u‖² ≥ r^{2⟨D⟩_{U†ψ_u}} > 0`.  By rotation invariance, `⟨D⟩_{U†ψ_u} = λ⟨D⟩_{ψ_u}`, with
`λ` fixed by the location of the hole [Eq. (S2)]."

Unnormalised form with `r = e^{-ℓ}`:
`‖e^{-ℓD} U†ψ̃_u‖² ≥ ‖ψ̃_u‖² e^{-2ℓλ⟨D⟩_{ψ_u}}` for every `u > 0`. -/
theorem jensen_mobius {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ‖F.ψt β u‖ ^ 2 * Real.exp (-(2 * Geometry.ellStar * (Geometry.lamStar * F.meanD β u)))
      ≤ ‖expNegD 𝒞.basis 𝒞.Δ Geometry.ellStar (𝒞.U.symm (F.ψt β u))‖ ^ 2 := by
  have hΔ := 𝒞.Δ_nonneg
  have hℓ : 0 ≤ Geometry.ellStar := Geometry.ellStar_pos.le
  have hnorm : ‖𝒞.U.symm (F.ψt β u)‖ = ‖F.ψt β u‖ := LinearIsometryEquiv.norm_map _ _
  have hφ : 𝒞.U.symm (F.ψt β u) ≠ 0 := by
    rw [← norm_pos_iff, hnorm]
    exact F.norm_ψt_pos hβ hu
  -- Jensen for the spectral measure of `D` in `φ = U† ψ̃_u`, and Möbius covariance
  have hmob := F.mobius β u hβ hu
  have hjen := jensen_spectral 𝒞.basis 𝒞.Δ hΔ (𝒞.U.symm (F.ψt β u)) hφ
    Geometry.ellStar hℓ hmob.summable
  rw [← norm_sq_expNegD_eq_tsum 𝒞.basis hΔ hℓ, hmob.tsum_eq, hnorm] at hjen
  refine le_trans (le_of_eq ?_) hjen
  rw [meanD, BulkCFT.energy, mul_div_assoc, mul_assoc]

/-- The final "`> 0`" of Eq. (16): `‖e^{-ℓD} U†ψ̃_u‖² > 0` for every `u > 0`. -/
theorem norm_sq_expNegD_symm_ψt_pos {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    0 < ‖expNegD 𝒞.basis 𝒞.Δ Geometry.ellStar (𝒞.U.symm (F.ψt β u))‖ ^ 2 :=
  lt_of_lt_of_le (mul_pos (pow_pos (F.norm_ψt_pos hβ hu) 2) (Real.exp_pos _))
    (F.jensen_mobius hβ hu)

/-- **Eqs. (15)–(16), unnormalised form, for every aspect ratio `u > 0`.**

"Maximizing the left-hand side of Eq. (15) over unit `v` and applying Jensen's inequality to the
spectral measure of `D` gives `a₀(u) ‖P‖_HS ≥ ‖r^D U†ψ_u‖² ≥ r^{2⟨D⟩_{U†ψ_u}} > 0`.  By rotation
invariance, `⟨D⟩_{U†ψ_u} = λ⟨D⟩_{ψ_u}`."

The chain `rp_cauchy_schwarz_general` (in the state `ψ̃_u`) and `jensen_mobius` (in the state
`ψ̃_{u+1/3} = e^{-πD/3}ψ̃_u`):
`‖ψ̃_{u+1/3}‖² e^{-2ℓλ⟨D⟩_{ψ_{u+1/3}}} ≤ ‖e^{-ℓD} U†ψ̃_{u+1/3}‖² ≤ z_B(β) e^{I⁽³⁾(1/2)} ‖ψ̃_u‖`.

The case `u = 2/3` is `BoundaryFlow.rp_jensen`. -/
theorem rp_jensen_general {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ‖F.ψt β (u + 1 / 3)‖ ^ 2
        * Real.exp (-(2 * Geometry.ellStar * (Geometry.lamStar * F.meanD β (u + 1 / 3))))
      ≤ F.zB β * Real.exp 𝒞.I3 * ‖F.ψt β u‖ :=
  (F.jensen_mobius hβ (by positivity)).trans (F.rp_cauchy_schwarz_general hβ hu)

/-- `rp_jensen_general` at `u = 2/3` is the statement `rp_jensen` of the main development. -/
theorem rp_jensen_of_general {β : ℝ} (hβ : 0 < β) :
    ‖F.ψt β 1‖ ^ 2 * Real.exp (-(2 * Geometry.ellStar * (Geometry.lamStar * F.meanD β 1)))
      ≤ F.zB β * Real.exp 𝒞.I3 * ‖F.ψt β (2 / 3)‖ := by
  have h := F.rp_jensen_general hβ (by norm_num : (0 : ℝ) < 2 / 3)
  rwa [show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num] at h

/-- The closed-channel norms in terms of vacuum amplitudes: `‖ψ̃_v‖ / ‖ψ̃_u‖ = a₀(u)/a₀(v)`
(because `⟨0|ψ̃_u⟩ = z_B(β)` does not depend on `u`).  For `v = u + s` this is the statement
"`e^{-πsD}|ψ_u⟩ = [a₀(u)/a₀(u+s)] |ψ_{u+s}⟩`" at the level of norms. -/
theorem norm_ratio_eq_general {β u v : ℝ} (hβ : 0 < β) (hu : 0 < u) (hv : 0 < v) :
    ‖F.ψt β v‖ / ‖F.ψt β u‖ = F.a0 β u / F.a0 β v := by
  have h1 := (F.norm_ψt_pos hβ hv).ne'
  have h2 := (F.norm_ψt_pos hβ hu).ne'
  have hz := (F.zB_pos hβ).ne'
  rw [a0, a0]
  field_simp

/-- **Eq. (16) for every aspect ratio `u > 0`**, in the form displayed in Sec. S4 (the statement
`BoundaryFlow.eq16` with `2/3` replaced by `u` and `1` by `u + 1/3`):
`a₀(u) e^{I⁽³⁾(1/2)} ≥ [a₀(u)/a₀(u+1/3)]² e^{-2λℓ⟨D⟩_{ψ_{u+1/3}}}`.

"Maximizing the left-hand side of Eq. (15) over unit `v` and applying Jensen's inequality to the
spectral measure of `D` gives `a₀(u) ‖P‖_HS ≥ ‖r^D U†ψ_u‖² ≥ r^{2⟨D⟩_{U†ψ_u}} > 0`.  By rotation
invariance, `⟨D⟩_{U†ψ_u} = λ⟨D⟩_{ψ_u}`, with `λ` fixed by the location of the hole."  Here
`r = e^{-ℓ}`, `‖P‖_HS` is replaced by its bound `e^{I⁽³⁾(1/2)}` (Eq. (14)), and the prefactor
`[a₀(u)/a₀(u+1/3)]² = ‖e^{-πD/3}ψ_u‖²` accounts for the concentric annulus of logarithmic width
`π/3` of Sec. S4. -/
theorem eq16_general {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    (F.a0 β u / F.a0 β (u + 1 / 3)) ^ 2
        * Real.exp (-(2 * Geometry.lamStar * Geometry.ellStar * F.meanD β (u + 1 / 3)))
      ≤ F.a0 β u * Real.exp 𝒞.I3 := by
  have hu' : 0 < u + 1 / 3 := by positivity
  have h := F.rp_jensen_general hβ hu
  have hn := F.norm_ψt_pos hβ hu
  rw [← F.norm_ratio_eq_general hβ hu hu', a0,
    show 2 * Geometry.lamStar * Geometry.ellStar * F.meanD β (u + 1 / 3)
      = 2 * Geometry.ellStar * (Geometry.lamStar * F.meanD β (u + 1 / 3)) by ring]
  have h' := div_le_div_of_nonneg_right h (pow_pos hn 2).le
  refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_))
  · field_simp
  · field_simp

/-- The left-hand side of Eq. (16) is positive ("`… ≥ r^{2⟨D⟩_{U†ψ_u}} > 0`"). -/
theorem eq16_general_pos {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    0 < (F.a0 β u / F.a0 β (u + 1 / 3)) ^ 2
        * Real.exp (-(2 * Geometry.lamStar * Geometry.ellStar * F.meanD β (u + 1 / 3))) :=
  mul_pos (pow_pos (div_pos (F.a0_pos hβ hu) (F.a0_pos hβ (by positivity))) 2) (Real.exp_pos _)

/-! ### The pressure estimate (12), integrated over an arbitrary interval of aspect ratios -/

/-- By the pressure estimate (12), `v ↦ log a₀(v) - (πc/12)(v - 1/(4v))` is nonincreasing on
`(0, ∞)`: its derivative is `π⟨D⟩_{ψ_v} - (πc/12)(1 + 1/(4v²)) ≤ 0`. -/
theorem log_a0_sub_antitoneOn {β : ℝ} (hβ : 0 < β) :
    AntitoneOn (fun v => Real.log (F.a0 β v) - π * 𝒞.c / 12 * (v - 1 / (4 * v)))
      (Set.Ioi 0) := by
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
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun v hv => (hderiv v hv).continuousAt.continuousWithinAt)
    (fun v hv => ?_) (fun v hv => ?_)
  · rw [interior_Ioi] at hv
    exact (hderiv v hv).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hv
    have hv0 : 0 < v := hv
    rw [(hderiv v hv0).deriv]
    have h := F.meanD_le hβ hv0
    have hπ := Real.pi_pos
    nlinarith

/-- The vacuum amplitude `a₀(u)` is nondecreasing in the aspect ratio (propagation projects onto
the vacuum): `∂_u log a₀(u) = π⟨D⟩_{ψ_u} ≥ 0`. -/
theorem log_a0_monotoneOn {β : ℝ} (hβ : 0 < β) :
    MonotoneOn (fun v => Real.log (F.a0 β v)) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun v hv => (F.hasDerivAt_log_a0 hβ hv).continuousAt.continuousWithinAt)
    (fun v hv => ?_) (fun v hv => ?_)
  · rw [interior_Ioi] at hv
    exact (F.hasDerivAt_log_a0 hβ hv).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hv
    have hv0 : 0 < v := hv
    rw [(F.hasDerivAt_log_a0 hβ hv0).deriv]
    exact mul_nonneg Real.pi_pos.le (F.meanD_nonneg hβ hv0)

/-- The pressure estimate (12) in integrated form, for all aspect ratios `0 < u ≤ v`:
`log a₀(v) - log a₀(u) = π ∫_u^v ⟨D⟩_{ψ_w} dw ≤ (πc/12) [(v - 1/(4v)) - (u - 1/(4u))]`
(the right-hand side is `(πc/12) ∫_u^v (1 + 1/(4w²)) dw`, see
`integral_pressure_weight_general`).  The case `u = 2/3`, `v = 1` is `log_a0_sub_le`. -/
theorem log_a0_sub_le_general {β u v : ℝ} (hβ : 0 < β) (hu : 0 < u) (huv : u ≤ v) :
    Real.log (F.a0 β v) - Real.log (F.a0 β u)
      ≤ π * 𝒞.c / 12 * ((v - 1 / (4 * v)) - (u - 1 / (4 * u))) := by
  have h := F.log_a0_sub_antitoneOn hβ (Set.mem_Ioi.2 hu) (Set.mem_Ioi.2 (hu.trans_le huv)) huv
  simp only at h
  linarith

/-- `∫_u^v (1 + 1/(4w²)) dw = (v - 1/(4v)) - (u - 1/(4u))` for `0 < u ≤ v`
(the case `u = 2/3`, `v = 1` is `Geometry.integral_pressure_weight`). -/
theorem integral_pressure_weight_general {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ w in u..v, (1 + 1 / (4 * w ^ 2)) = (v - 1 / (4 * v)) - (u - 1 / (4 * u)) := by
  have hpos : ∀ x ∈ Set.uIcc u v, 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    exact lt_of_lt_of_le hu hx.1
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun w : ℝ => w - 1 / (4 * w)) (1 + 1 / (4 * x ^ 2)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (hpos x hx).ne'
    have h1 : HasDerivAt (fun w : ℝ => 4 * w) 4 x := by
      simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun w : ℝ => w - 1 / (4 * w))
        (1 - (0 * (4 * x) - 1 * 4) / (4 * x) ^ 2) x :=
      (hasDerivAt_id' x).sub ((hasDerivAt_const x (1 : ℝ)).div h1 (by positivity))
    convert h2 using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun w : ℝ => 1 + 1 / (4 * w ^ 2)) MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx0 : x ≠ 0 := (hpos x hx).ne'
    apply ContinuousAt.continuousWithinAt
    have : (4 * x ^ 2) ≠ 0 := by positivity
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

/-! ### The explicit coefficient `K(u)` and the bound at every aspect ratio -/

/-- The coefficient of `c` in the entropy bound obtained from the strip state `ψ_u`:
`K(u) = π(u+1/3)/12 + (π/12)(1/3 + 1/(4u) - 1/(4(u+1/3))) + 2λℓ·(1/12)(1 + 1/(4(u+1/3)²))`.

The three terms are those of the paragraph before Eq. (S4), in the order of
`Geometry.coefficient_assembly`:
* the Casimir term `πc u'/12` of Eq. (10) on the strip of aspect ratio `u' = u + 1/3`;
* the integrated pressure bound `π ∫_u^{u+1/3} ⟨D⟩_{ψ_v} dv ≤ (πc/12) ∫_u^{u+1/3} (1 + 1/(4v²)) dv`
  (see `aspectK_eq_integral`);
* the Jensen exponent `2λℓ⟨D⟩_{ψ_{u+1/3}} ≤ 2λℓ (c/12)(1 + 1/(4(u+1/3)²))`,
  with `ℓ = Geometry.ellStar`, `λ = Geometry.lamStar` the constants of Eq. (S3).

At the value `u = 2/3` used in the paper, `K(2/3) = 35π/288 + 5λℓ/24` is the coefficient of
Eq. (S4) (`aspectK_two_thirds`), which is `< 1` (`aspectK_two_thirds_lt_one`). -/
noncomputable def aspectK (u : ℝ) : ℝ :=
  π * (u + 1 / 3) / 12
    + π / 12 * (1 / 3 + 1 / (4 * u) - 1 / (4 * (u + 1 / 3)))
    + 2 * Geometry.lamStar * Geometry.ellStar * (1 / 12 * (1 + 1 / (4 * (u + 1 / 3) ^ 2)))

/-- `K(u)` assembled as in `Geometry.coefficient_assembly`: Casimir term, integrated pressure
weight over `[u, u + 1/3]`, and Jensen exponent. -/
theorem aspectK_eq_integral {u : ℝ} (hu : 0 < u) :
    aspectK u = π * (u + 1 / 3) / 12
      + π * (1 / 12 * ∫ v in u..(u + 1 / 3), (1 + 1 / (4 * v ^ 2)))
      + 2 * Geometry.lamStar * Geometry.ellStar * (1 / 12 * (1 + 1 / (4 * (u + 1 / 3) ^ 2))) := by
  rw [integral_pressure_weight_general hu (by linarith), aspectK]
  ring

/-- `K(u) > 0` for every `u > 0`. -/
theorem aspectK_pos {u : ℝ} (hu : 0 < u) : 0 < aspectK u := by
  have hu' : 0 < u + 1 / 3 := by positivity
  have hπ := Real.pi_pos
  have hlam := Geometry.lamStar_pos
  have hell := Geometry.ellStar_pos
  have h1 : 1 / (4 * (u + 1 / 3)) ≤ 1 / (4 * u) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 0 < π / 12 * (1 / 3 + 1 / (4 * u) - 1 / (4 * (u + 1 / 3))) :=
    mul_pos (by positivity) (by linarith)
  have h3 : 0 < π * (u + 1 / 3) / 12 := by positivity
  have h4 : 0 < 2 * Geometry.lamStar * Geometry.ellStar
      * (1 / 12 * (1 + 1 / (4 * (u + 1 / 3) ^ 2))) := by positivity
  unfold aspectK
  linarith

/-- **Consistency with Eq. (S4).**  At the aspect ratio `u = 2/3` used in the paper, `K(u)` is
exactly the coefficient `35π/288 + 5λℓ/24` of `c` in Eq. (S4). -/
theorem aspectK_two_thirds :
    aspectK (2 / 3) = 35 * π / 288 + 5 * Geometry.lamStar * Geometry.ellStar / 24 := by
  unfold aspectK
  norm_num
  ring

/-- Eq. (S4): `K(2/3) = 35π/288 + 5λℓ/24 < 1`. -/
theorem aspectK_two_thirds_lt_one : aspectK (2 / 3) < 1 := by
  rw [aspectK_two_thirds]
  exact Geometry.coefficient_lt_one

/-- **Eq. (17) for every aspect ratio.**  For every `u > 0`,
`-log a₀(u+1/3) + πc(u+1/3)/12 ≤ I⁽³⁾(1/2) + c K(u)`.

"At any fixed `u`, the pressure estimate (12) therefore bounds the exponent uniformly in `B` and
`T`."  Proof as in Sec. S4: the logarithm of `eq16_general`,
`-log a₀(u+1/3) ≤ I⁽³⁾(1/2) + π ∫_u^{u+1/3} ⟨D⟩_{ψ_v} dv + 2λℓ⟨D⟩_{ψ_{u+1/3}}`,
and the pressure estimate (12) for both terms.  The case `u = 2/3` (with `K(2/3) < 1`) is
`BoundaryFlow.eq17`. -/
theorem eq17_general {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    -Real.log (F.a0 β (u + 1 / 3)) + π * 𝒞.c * (u + 1 / 3) / 12 ≤ 𝒞.I3 + 𝒞.c * aspectK u := by
  have hu' : 0 < u + 1 / 3 := by positivity
  have ha1 := F.a0_pos hβ hu'
  have ha2 := F.a0_pos hβ hu
  have h16 := F.eq16_general hβ hu
  -- take logarithms in Eq. (16)
  have hlog := Real.log_le_log (F.eq16_general_pos hβ hu) h16
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    Real.log_div ha2.ne' ha1.ne', Real.log_mul ha2.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  push_cast at hlog
  have hint := F.log_a0_sub_le_general hβ hu (by linarith : u ≤ u + 1 / 3)
  have hD := F.meanD_le hβ hu'
  have hlam : 0 ≤ 2 * Geometry.lamStar * Geometry.ellStar :=
    mul_nonneg (mul_nonneg zero_le_two Geometry.lamStar_pos.le) Geometry.ellStar_pos.le
  have hmul := mul_le_mul_of_nonneg_left hD hlam
  have hK : 𝒞.c * aspectK u = π * 𝒞.c * (u + 1 / 3) / 12
      + π * 𝒞.c / 12 * ((u + 1 / 3 - 1 / (4 * (u + 1 / 3))) - (u - 1 / (4 * u)))
      + 2 * Geometry.lamStar * Geometry.ellStar
          * (𝒞.c / 12 * (1 + 1 / (4 * (u + 1 / 3) ^ 2))) := by
    unfold aspectK
    ring
  linarith

/-- The vacuum amplitude is bounded below uniformly in the boundary interaction `B` and the
temperature: `a₀(u+1/3) ≥ exp[-I⁽³⁾(1/2) - c K(u) + πc(u+1/3)/12]` for every `u > 0`. -/
theorem a0_ge_of_aspect_ratio {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    Real.exp (-𝒞.I3 - 𝒞.c * aspectK u + π * 𝒞.c * (u + 1 / 3) / 12) ≤ F.a0 β (u + 1 / 3) := by
  have ha := F.a0_pos hβ (by positivity : 0 < u + 1 / 3)
  have h := F.eq17_general hβ hu
  rw [← Real.le_log_iff_exp_le ha]
  linarith

/-- **The entropy bound at every aspect ratio.**  For every temperature `T > 0` and every
`u > 0`, `s_B(T) ≥ -I⁽³⁾(1/2) - c K(u)`, with the explicit coefficient `K(u) = aspectK u`.

"At any fixed `u`, the pressure estimate (12) therefore bounds the exponent uniformly in `B` and
`T`.  Together with Eqs. (10) and (14), this already excludes an infinite entropy loss."

Proof: Eq. (10) on the strip `L = (u + 1/3)/T` and `eq17_general`.  At `u = 2/3` the coefficient
is `K(2/3) = 35π/288 + 5λℓ/24 < 1` (`aspectK_two_thirds`, `aspectK_two_thirds_lt_one`), so this
is the first line of Eq. (3) with the unrounded coefficient of Eq. (S4)
(`sB_ge_two_thirds`, `main_bound_of_aspect_ratio`). -/
theorem sB_ge_of_aspect_ratio {T u : ℝ} (hT : 0 < T) (hu : 0 < u) :
    -𝒞.I3 - 𝒞.c * aspectK u ≤ F.sB T := by
  have hβ : 0 < 1 / T := one_div_pos.2 hT
  have hu' : 0 < u + 1 / 3 := by positivity
  -- Eq. (10) on the strip `L = (u + 1/3) β`, i.e. aspect ratio `LT = u + 1/3`
  obtain ⟨h1, h2⟩ := F.eq10 (div_pos hu' hT) hT
  rw [div_mul_cancel₀ _ hT.ne'] at h2
  rw [h2] at h1
  have h3 := F.eq17_general hβ hu
  linarith

/-- The first line of Eq. (3) with the unrounded coefficient of Eq. (S4):
`s_B(T) ≥ -I⁽³⁾(1/2) - c (35π/288 + 5λℓ/24)`.  This is `sB_ge_of_aspect_ratio` at `u = 2/3`. -/
theorem sB_ge_two_thirds {T : ℝ} (hT : 0 < T) :
    -𝒞.I3 - 𝒞.c * (35 * π / 288 + 5 * Geometry.lamStar * Geometry.ellStar / 24) ≤ F.sB T := by
  have h := F.sB_ge_of_aspect_ratio hT (by norm_num : (0 : ℝ) < 2 / 3)
  rwa [aspectK_two_thirds] at h

/-- `sB_ge_of_aspect_ratio` at `u = 2/3` implies the main bound `s_B(T) ≥ -I⁽³⁾(1/2) - c`
(`BoundaryFlow.main_bound`), because `K(2/3) < 1` and `c ≥ 0`. -/
theorem main_bound_of_aspect_ratio {T : ℝ} (hT : 0 < T) : -𝒞.I3 - 𝒞.c ≤ F.sB T := by
  have h := F.sB_ge_of_aspect_ratio hT (by norm_num : (0 : ℝ) < 2 / 3)
  have hK := mul_le_mul_of_nonneg_left aspectK_two_thirds_lt_one.le 𝒞.c_nonneg
  linarith

/-- The residual entropy obeys the bound at every aspect ratio:
`s_B(0) ≥ -I⁽³⁾(1/2) - c K(u)`. -/
theorem s0_ge_of_aspect_ratio {u : ℝ} (hu : 0 < u) : -𝒞.I3 - 𝒞.c * aspectK u ≤ F.s0 := by
  refine ge_of_tendsto F.tendsto_sB ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  exact F.sB_ge_of_aspect_ratio hT hu

/-- "Together with Eqs. (10) and (14), this already excludes an infinite entropy loss": for every
`u > 0` the entropy lost upon cooling from `T₀` to zero temperature is at most
`s_B(T₀) + I⁽³⁾(1/2) + c K(u)`. -/
theorem entropy_loss_le_of_aspect_ratio {T0 u : ℝ} (hT0 : 0 < T0) (hu : 0 < u) :
    0 ≤ F.sB T0 - F.s0 ∧ F.sB T0 - F.s0 ≤ F.sB T0 + 𝒞.I3 + 𝒞.c * aspectK u := by
  have h := F.s0_ge_of_aspect_ratio hu
  have h' := F.s0_le_sB hT0
  exact ⟨by linarith, by linarith⟩

/-! ### Shifts of the boundary energy -/

/-- If the boundary partition functions of two flows differ by a Boltzmann factor `e^{-βe}`
(a constant shift `e` of the boundary energy), their boundary free energies differ by the
constant `e`. -/
theorem FB_eq_of_zB_shift {𝒞' : BulkCFT} (F' : BoundaryFlow 𝒞') (e : ℝ)
    (h : ∀ β : ℝ, 0 < β → F'.zB β = Real.exp (-(β * e)) * F.zB β) {T : ℝ} (hT : 0 < T) :
    F'.FB T = e + F.FB T := by
  have hβ : 0 < 1 / T := one_div_pos.2 hT
  have hT0 : T ≠ 0 := hT.ne'
  rw [FB, FB, h (1 / T) hβ, Real.log_mul (Real.exp_pos _).ne' (F.zB_pos hβ).ne', Real.log_exp]
  field_simp
  ring

/-- **"A constant shift of the boundary energy drops out of `s_B`."**  (Sentence after Eq. (8).)

If the boundary partition function of a flow `F'` (of a possibly different bulk theory) is
`z_B'(β) = e^{-βe} z_B(β)` for all `β > 0`, then `F'` and `F` have the same boundary entropy at
every temperature. -/
theorem sB_eq_of_zB_shift {𝒞' : BulkCFT} (F' : BoundaryFlow 𝒞') (e : ℝ)
    (h : ∀ β : ℝ, 0 < β → F'.zB β = Real.exp (-(β * e)) * F.zB β) {T : ℝ} (hT : 0 < T) :
    F'.sB T = F.sB T := by
  have hev : F'.FB =ᶠ[𝓝 T] fun t => e + F.FB t := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    exact F.FB_eq_of_zB_shift F' e h ht
  rw [sB, sB, hev.deriv_eq, deriv_const_add]

/-- The degeneracy of a conformal boundary is positive: `z_B(β) = g e^{-βe}` implies `g > 0`
(because `z_B > 0`). -/
theorem pos_of_conformal_shift {g e : ℝ}
    (hg : ∀ β : ℝ, 0 < β → F.zB β = g * Real.exp (-(β * e))) : 0 < g := by
  have h := F.zB_pos one_pos
  rw [hg 1 one_pos] at h
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 h

/-- For a conformal boundary with boundary energy `e`, i.e. `z_B(β) = g e^{-βe}` for all `β`,
the boundary entropy is `s_B = log g` at every temperature: the shift drops out. -/
theorem sB_of_conformal_shift {g e : ℝ}
    (hg : ∀ β : ℝ, 0 < β → F.zB β = g * Real.exp (-(β * e))) {T : ℝ} (hT : 0 < T) :
    F.sB T = Real.log g := by
  have hgpos : 0 < g := F.pos_of_conformal_shift hg
  have hev : F.FB =ᶠ[𝓝 T] fun t => e + -t * Real.log g := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    have ht0 : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
    rw [FB, hg (1 / t) (one_div_pos.2 ht), Real.log_mul hgpos.ne' (Real.exp_pos _).ne',
      Real.log_exp]
    field_simp
    ring
  have hd : HasDerivAt (fun t : ℝ => -t * Real.log g) (-Real.log g) T := by
    simpa using (hasDerivAt_id' T).fun_neg.mul_const (Real.log g)
  rw [sB, hev.deriv_eq, deriv_const_add, hd.deriv, neg_neg]

/-- **"For a conformal boundary it gives `g_B ≥ exp[-I⁽³⁾(1/2) - c]`"**, for an arbitrary
normalisation of the boundary energy: if `z_B(β) = g e^{-βe}` for all `β > 0`, then
`g ≥ exp(-I⁽³⁾(1/2) - c)`.  ("A constant shift of the boundary energy drops out of `s_B`"; the
case `e = 0` is `conformal_boundary_bound`.) -/
theorem conformal_boundary_bound_shift {g e : ℝ}
    (hg : ∀ β : ℝ, 0 < β → F.zB β = g * Real.exp (-(β * e))) :
    Real.exp (-𝒞.I3 - 𝒞.c) ≤ g := by
  have hgpos : 0 < g := F.pos_of_conformal_shift hg
  have h := F.main_bound one_pos
  rw [F.sB_of_conformal_shift hg one_pos] at h
  calc Real.exp (-𝒞.I3 - 𝒞.c) ≤ Real.exp (Real.log g) := Real.exp_le_exp.2 h
    _ = g := Real.exp_log hgpos

/-- The conformal-boundary bound at every aspect ratio and for every boundary energy:
`z_B(β) = g e^{-βe}` implies `g ≥ exp(-I⁽³⁾(1/2) - c K(u))` for every `u > 0`. -/
theorem conformal_boundary_bound_shift_of_aspect_ratio {g e : ℝ}
    (hg : ∀ β : ℝ, 0 < β → F.zB β = g * Real.exp (-(β * e))) {u : ℝ} (hu : 0 < u) :
    Real.exp (-𝒞.I3 - 𝒞.c * aspectK u) ≤ g := by
  have hgpos : 0 < g := F.pos_of_conformal_shift hg
  have h := F.sB_ge_of_aspect_ratio one_pos hu
  rw [F.sB_of_conformal_shift hg one_pos] at h
  calc Real.exp (-𝒞.I3 - 𝒞.c * aspectK u) ≤ Real.exp (Real.log g) := Real.exp_le_exp.2 h
    _ = g := Real.exp_log hgpos

/-! ### The case `c = 0`: the closed-channel state is the vacuum -/

/-- For `c = 0` the pressure estimate (12) forces `⟨D⟩_{ψ_u} = 0`. -/
theorem meanD_eq_zero_of_c_eq_zero (hc : 𝒞.c = 0) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    F.meanD β u = 0 := by
  have h1 := F.meanD_le hβ hu
  have h2 := F.meanD_nonneg hβ hu
  rw [hc, zero_div, zero_mul] at h1
  exact le_antisymm h1 h2

/-- **For `c = 0` the hypotheses force `e^{-πuD}|B_β⟩ = z_B(β)|0⟩`.**

If the bulk central charge vanishes, the closed-channel state of every boundary flow is
proportional to the vacuum: by the quantum energy inequality (11) (through the pressure
estimate (12)) `⟨D⟩_{ψ_u} ≤ (c/12)(1 + 1/(4u²)) = 0`, and by uniqueness of the vacuum and the
bulk gap every other basis state has `Δᵢ ≥ Δ₁ > 0`, so its weight `|⟨i|B_β⟩|²` vanishes.

Hence a `c = 0` inhabitant of `BoundaryFlow` (e.g. the decoupled impurity of `Model/Trivial.lean`)
satisfies `P_vac`, `mobius`, `qei` and the Cauchy–Schwarz/Jensen step only in their degenerate,
vacuum-only form. -/
theorem ψt_eq_vac_of_c_eq_zero (hc : 𝒞.c = 0) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    F.ψt β u = ((F.zB β : ℝ) : ℂ) • 𝒞.Ω := by
  have h2πu : 0 < 2 * π * u := by positivity
  have hw := F.weight_nonneg β
  have hsum := summable_laplaceMoment' (w := F.weight β) (E := 𝒞.Δ) hw
    (fun t ht => F.summable_weight hβ ht) 1 h2πu
  -- the energy `⟨ψ̃_u|D|ψ̃_u⟩` vanishes
  have hE : 𝒞.energy (F.ψt β u) = 0 := by
    have hm := F.meanD_eq_zero_of_c_eq_zero hc hβ hu
    have hn := F.norm_ψt_pos hβ hu
    rw [meanD, div_eq_zero_iff] at hm
    rcases hm with hm | hm
    · exact hm
    · exact absurd hm (pow_pos hn 2).ne'
  rw [F.energy_ψt hβ hu, laplaceMoment] at hE
  have hnn : ∀ i, 0 ≤ F.weight β i * 𝒞.Δ i ^ 1 * Real.exp (-(2 * π * u * 𝒞.Δ i)) := by
    intro i
    have := hw i
    have := 𝒞.Δ_nonneg i
    positivity
  have hzero := (hasSum_zero_iff_of_nonneg hnn).1 (hE ▸ hsum.hasSum)
  -- all non-vacuum weights vanish
  have hwt : ∀ i, i ≠ 𝒞.vac → F.weight β i = 0 := by
    intro i hi
    have h := congrFun hzero i
    simp only [Pi.zero_apply, pow_one] at h
    have hΔ : 0 < 𝒞.Δ i := lt_of_lt_of_le 𝒞.gap_pos (𝒞.gap_le i hi)
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hΔ.ne'
    · exact absurd h (Real.exp_pos _).ne'
  refine ext_inner_basis 𝒞.basis fun i => ?_
  by_cases hi : i = 𝒞.vac
  · subst hi
    have h := F.inner_vac_ψt hβ hu
    rw [BulkCFT.Ω] at h
    rw [h, inner_smul_right, BulkCFT.Ω, inner_self_eq_norm_sq_to_K,
      𝒞.basis.orthonormal.norm_eq_one]
    simp
  · have h0 : ‖⟪𝒞.basis i, F.ψt β u⟫_ℂ‖ ^ 2 = 0 := by
      rw [← F.weight_mul_exp hβ hu i, hwt i hi, zero_mul]
    have h1 : ⟪𝒞.basis i, F.ψt β u⟫_ℂ = 0 := by
      simpa using h0
    rw [h1, inner_smul_right, BulkCFT.Ω, 𝒞.basis.orthonormal.inner_eq_zero hi, mul_zero]

/-- For `c = 0` the closed-channel state has norm `z_B(β)`. -/
theorem norm_ψt_of_c_eq_zero (hc : 𝒞.c = 0) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ‖F.ψt β u‖ = F.zB β := by
  rw [F.ψt_eq_vac_of_c_eq_zero hc hβ hu, norm_smul, 𝒞.norm_Ω, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (F.zB_pos hβ)]

/-- For `c = 0` the normalised strip state is the vacuum: `a₀(u) = 1` for every `u > 0`. -/
theorem a0_eq_one_of_c_eq_zero (hc : 𝒞.c = 0) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    F.a0 β u = 1 := by
  rw [a0, F.norm_ψt_of_c_eq_zero hc hβ hu, div_self (F.zB_pos hβ).ne']

/-- For `c = 0` the strip partition function does not depend on the width of the strip:
`Z(L, β) = z_B(β)²` for all `L, β > 0`.  (The two ends of the strip decouple completely: a
`c = 0` model has no bulk.) -/
theorem Zstrip_eq_of_c_eq_zero (hc : 𝒞.c = 0) {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    F.Zstrip L β = F.zB β ^ 2 := by
  rw [F.eq6 hL hβ, F.norm_ψt_of_c_eq_zero hc hβ (div_pos hL hβ), hc, mul_zero, zero_mul,
    zero_div, Real.exp_zero, one_mul]

end BoundaryFlow

end ImpurityBound

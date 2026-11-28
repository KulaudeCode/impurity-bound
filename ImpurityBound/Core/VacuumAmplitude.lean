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
  sorry

/-- The vacuum is a unit vector. -/
theorem norm_Ω : ‖𝒞.Ω‖ = 1 := by
  sorry

/-- The normalisation `P(|0⟩, |0⟩) = |0⟩`: filling both holes with vacua leaves a disk. -/
theorem P_vac_vac : 𝒞.P 𝒞.Ω 𝒞.Ω = 𝒞.Ω := by
  sorry

end BulkCFT

namespace BoundaryFlow

variable {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞)

/-- Matrix elements of the closed-channel state at any `u > 0` in terms of those at `u = 1`. -/
theorem inner_basis_ψt {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (i : 𝒞.ι) :
    ⟪𝒞.basis i, F.ψt β u⟫_ℂ
      = ((Real.exp (-(π * (u - 1) * 𝒞.Δ i)) : ℝ) : ℂ) * ⟪𝒞.basis i, F.ψt β 1⟫_ℂ := by
  sorry

/-- The closed-channel spectral weights `|⟨i|B_β⟩|²` of the boundary state. -/
noncomputable def weight (β : ℝ) (i : 𝒞.ι) : ℝ :=
  Real.exp (2 * π * 𝒞.Δ i) * ‖⟪𝒞.basis i, F.ψt β 1⟫_ℂ‖ ^ 2

theorem weight_nonneg (β : ℝ) (i : 𝒞.ι) : 0 ≤ F.weight β i := by
  sorry

/-- The vacuum weight is `z_B(β)²`. -/
theorem weight_vac (β : ℝ) : F.weight β 𝒞.vac = F.zB β ^ 2 := by
  sorry

/-- The Laplace sums of the weights converge for every `t > 0`. -/
theorem summable_weight {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    Summable (fun i => F.weight β i * Real.exp (-(t * 𝒞.Δ i))) := by
  sorry

/-- `‖e^{-πuD}|B_β⟩‖² = ∑ᵢ |⟨i|B_β⟩|² e^{-2πuΔᵢ}`. -/
theorem norm_sq_ψt {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ‖F.ψt β u‖ ^ 2 = laplaceSum (F.weight β) 𝒞.Δ (2 * π * u) := by
  sorry

/-- `⟨e^{-πuD}B_β| D |e^{-πuD}B_β⟩ = ∑ᵢ Δᵢ |⟨i|B_β⟩|² e^{-2πuΔᵢ}`. -/
theorem energy_ψt {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    𝒞.energy (F.ψt β u) = laplaceMoment (F.weight β) 𝒞.Δ 1 (2 * π * u) := by
  sorry

/-- Eq. (6): `Z(L, β) = e^{πcL/(6β)} ‖e^{-πLD/β}|B_β⟩‖²`. -/
theorem eq6 {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    F.Zstrip L β = Real.exp (π * 𝒞.c * L / (6 * β)) * ‖F.ψt β (L / β)‖ ^ 2 := by
  sorry

theorem Zstrip_pos {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) : 0 < F.Zstrip L β := by
  sorry

theorem norm_ψt_pos {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) : 0 < ‖F.ψt β u‖ := by
  sorry

/-- Eqs. (15)–(16), unnormalised form (Sec. S4): reflection positivity + Cauchy–Schwarz, the
vacuum-filled annulus `e^{-πD/3} U e^{-ℓD}`, Jensen's inequality for the spectral measure of `D`,
and the Möbius covariance (S2). -/
theorem rp_jensen {β : ℝ} (hβ : 0 < β) :
    ‖F.ψt β 1‖ ^ 2 * Real.exp (-(2 * Geometry.ellStar * (Geometry.lamStar * F.meanD β 1)))
      ≤ F.zB β * Real.exp 𝒞.I3 * ‖F.ψt β (2 / 3)‖ := by
  sorry

/-- `⟨0|e^{-πuD}|B_β⟩ = z_B(β)` for every `u > 0`: the vacuum amplitude of the boundary state is
real, nonnegative and independent of `u`. -/
theorem inner_vac_ψt {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ⟪𝒞.Ω, F.ψt β u⟫_ℂ = ((F.zB β : ℝ) : ℂ) := by
  sorry

/-- "Reflection positivity gives `a₀(u) > 0` and hence `z_B(β) > 0`." -/
theorem zB_pos {β : ℝ} (hβ : 0 < β) : 0 < F.zB β := by
  sorry

theorem a0_pos {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) : 0 < F.a0 β u := by
  sorry

/-- The vacuum amplitude of a unit vector is at most one. -/
theorem a0_le_one {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) : F.a0 β u ≤ 1 := by
  sorry

/-- Eq. (7): `|a₀(u)|² = e^{πcu/6} |z_B(β)|² / Z(L, β)` with `L = uβ`. -/
theorem eq7 {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    F.a0 β u ^ 2 = Real.exp (π * 𝒞.c * u / 6) * F.zB β ^ 2 / F.Zstrip (u * β) β := by
  sorry

/-- `e^{-πD/3}|ψ_{2/3}⟩ = [a₀(2/3)/a₀(1)] |ψ₁⟩`, as a statement about norms:
`‖ψ̃₁‖ / ‖ψ̃_{2/3}‖ = a₀(2/3)/a₀(1)`. -/
theorem norm_ratio_eq {β : ℝ} (hβ : 0 < β) :
    ‖F.ψt β 1‖ / ‖F.ψt β (2 / 3)‖ = F.a0 β (2 / 3) / F.a0 β 1 := by
  sorry

theorem meanD_nonneg {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) : 0 ≤ F.meanD β u := by
  sorry

/-- `∂_u log a₀(u) = π ⟨D⟩_{ψ_u}`. -/
theorem hasDerivAt_log_a0 {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasDerivAt (fun v => Real.log (F.a0 β v)) (π * F.meanD β u) u := by
  sorry

/-- Eq. (12), first equality: `⟨D⟩_{ψ_u} = c/12 - β²p/(2π)`. -/
theorem meanD_eq_pressure {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    F.meanD β u = 𝒞.c / 12 - β ^ 2 * F.pressure (u * β) β / (2 * π) := by
  sorry

/-- The pressure bound `p ≥ -(2c/(12π)) (π/(2L))² = -πc/(24L²)` from the chiral quantum energy
inequality (11) and the lowest Dirichlet eigenvalue `π²/(2L)²`. -/
theorem pressure_ge {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    -(π * 𝒞.c / (24 * L ^ 2)) ≤ F.pressure L β := by
  sorry

/-- Eq. (12): `⟨D⟩_{ψ_u} ≤ (c/12)(1 + 1/(4u²))`. -/
theorem meanD_le {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    F.meanD β u ≤ 𝒞.c / 12 * (1 + 1 / (4 * u ^ 2)) := by
  sorry

/-- Eq. (16) in the form displayed in Sec. S4:
`a₀(2/3) e^{I⁽³⁾(1/2)} ≥ [a₀(2/3)/a₀(1)]² e^{-2λℓ⟨D⟩_{ψ₁}}`. -/
theorem eq16 {β : ℝ} (hβ : 0 < β) :
    (F.a0 β (2 / 3) / F.a0 β 1) ^ 2
        * Real.exp (-(2 * Geometry.lamStar * Geometry.ellStar * F.meanD β 1))
      ≤ F.a0 β (2 / 3) * Real.exp 𝒞.I3 := by
  sorry

/-- `π ∫_{2/3}^1 ⟨D⟩_{ψ_v} dv ≤ 11πc/288`, in integrated form:
`log a₀(1) - log a₀(2/3) ≤ 11πc/288`. -/
theorem log_a0_sub_le {β : ℝ} (hβ : 0 < β) :
    Real.log (F.a0 β 1) - Real.log (F.a0 β (2 / 3)) ≤ 11 * π * 𝒞.c / 288 := by
  sorry

/-- The displayed inequality before Eq. (S4):
`-log a₀(1) ≤ I⁽³⁾(1/2) + π∫_{2/3}^1⟨D⟩ + 2λℓ⟨D⟩_{ψ₁}`, with the pressure bounds inserted. -/
theorem neg_log_a0_le {β : ℝ} (hβ : 0 < β) :
    -Real.log (F.a0 β 1)
      ≤ 𝒞.I3 + 11 * π * 𝒞.c / 288 + 2 * Geometry.lamStar * Geometry.ellStar * (5 * 𝒞.c / 48) := by
  sorry

/-- Eq. (17): `-log a₀(1) + πc/12 ≤ I⁽³⁾(1/2) + c`. -/
theorem eq17 {β : ℝ} (hβ : 0 < β) :
    -Real.log (F.a0 β 1) + π * 𝒞.c / 12 ≤ 𝒞.I3 + 𝒞.c := by
  sorry

end BoundaryFlow

end ImpurityBound

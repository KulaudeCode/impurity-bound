import Mathlib
import ImpurityBound.Core.MainBound
import ImpurityBound.Thermo.HeatCapacity

/-!
# Residual entropy and boundary heat capacity: Eqs. (1), (4), (18), (19) and `C_B → 0`

* `sB_monotoneOn` — the thermal g-theorem in the form "`s_B` decreases upon cooling".
* `tendsto_sB`, `s0_ge` — the residual entropy `s_B(0) = lim_{T→0} s_B(T)` exists, is finite, and
  obeys `s_B(0) ≥ -I⁽³⁾(1/2) - c`.
* `eq4` — Eq. (4): `0 ≤ s_B(T₀) - s_B(0) = ∫₀^{T₀} C_B/T dT ≤ s_B(T₀) + I⁽³⁾(1/2) + c`.
* `eq18_integral`, `eq18` — Eq. (18): `F_B(T) = e_B - ∫₀ᵀ s_B = e_B - T s_B(0) + o(T)`.
* `eq19` — Eq. (19), with the prefactor bounded uniformly in `B` and `T` by Eq. (17)
  (`a0_inv_sq_le`).
* `eq1` — Eq. (1): `s_B(T) = ½ lim_{L→∞} [S_BB(L,T) - (πc/3) L T]` (Sec. S2).
* `contDiffOn_log_zB`, `tendsto_CB` — Sec. S5: `log z_B` is `C²` and
  `C_B(T) = β² ∂_β² log z_B(β) → 0` as `T ↓ 0`.
* `crossover_losses` — "An infinite sequence of crossovers is possible only if the entropy lost
  per crossover tends to zero."
-/

open scoped InnerProductSpace ContDiff ComplexConjugate
open Real Filter Topology MeasureTheory

namespace ImpurityBound

namespace BoundaryFlow

variable {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞)

/-- The thermal g-theorem: the boundary entropy decreases upon cooling. -/
theorem sB_monotoneOn : MonotoneOn F.sB (Set.Ioi 0) := by
  sorry

/-- The residual entropy `s_B(0) = lim_{T ↓ 0} s_B(T)`. -/
noncomputable def s0 : ℝ := limUnder (𝓝[>] (0 : ℝ)) F.sB

/-- The zero-temperature boundary energy `e_B = lim_{T ↓ 0} F_B(T)`. -/
noncomputable def eB : ℝ := limUnder (𝓝[>] (0 : ℝ)) F.FB

/-- "Since `s_B(T)` decreases upon cooling and is bounded below by Eq. (3), the residual entropy
`s_B(0) = lim_{T→0} s_B(T)` exists and is finite." -/
theorem tendsto_sB : Tendsto F.sB (𝓝[>] 0) (𝓝 F.s0) := by
  sorry

/-- The residual entropy obeys the bound (3). -/
theorem s0_ge : -𝒞.I3 - 𝒞.c ≤ F.s0 := by
  sorry

theorem s0_le_sB {T : ℝ} (hT : 0 < T) : F.s0 ≤ F.sB T := by
  sorry

theorem tendsto_FB : Tendsto F.FB (𝓝[>] 0) (𝓝 F.eB) := by
  sorry

/-- Eq. (18), integral form: `F_B(T) = e_B - ∫₀ᵀ s_B(t) dt`. -/
theorem eq18_integral {T : ℝ} (hT : 0 < T) :
    F.FB T = F.eB - ∫ t in (0 : ℝ)..T, F.sB t := by
  sorry

/-- Eq. (18): `F_B(T) = e_B - T s_B(0) + o(T)`. -/
theorem eq18 : (fun T => F.FB T - (F.eB - T * F.s0)) =o[𝓝[>] 0] (fun T => T) := by
  sorry

/-- With the boundary energy subtracted, `log z_B(β) → s_B(0)` as `β → ∞`. -/
theorem tendsto_log_zB :
    Tendsto (fun β => Real.log (F.zB β) + β * F.eB) atTop (𝓝 F.s0) := by
  sorry

/-- Eq. (19): on a strip of aspect ratio `u ≥ 1` the relative contribution of the nonvacuum
states is suppressed by the bulk gap,
`0 ≤ Z(L,β)/(e^{πcu/6} z_B(β)²) - 1 ≤ [a₀(1)⁻² - 1] e^{-2π(u-1)Δ₁}`. -/
theorem eq19 {β u : ℝ} (hβ : 0 < β) (hu : 1 ≤ u) :
    0 ≤ F.Zstrip (u * β) β / (Real.exp (π * 𝒞.c * u / 6) * F.zB β ^ 2) - 1 ∧
    F.Zstrip (u * β) β / (Real.exp (π * 𝒞.c * u / 6) * F.zB β ^ 2) - 1
      ≤ ((F.a0 β 1)⁻¹ ^ 2 - 1) * Real.exp (-(2 * π * (u - 1) * 𝒞.gap)) := by
  sorry

/-- "Equation (17) bounds the prefactor uniformly in `B` and `T`." -/
theorem a0_inv_sq_le {β : ℝ} (hβ : 0 < β) :
    (F.a0 β 1)⁻¹ ^ 2 ≤ Real.exp (2 * (𝒞.I3 + 𝒞.c - π * 𝒞.c / 12)) := by
  sorry

/-- Eq. (19) in logarithmic form with the uniform prefactor: for `L ≥ β`,
`0 ≤ log Z(L,β) - πcL/(6β) - 2 log z_B(β) ≤ K e^{-2π(L/β-1)Δ₁}`,
`K = exp(2(I⁽³⁾(1/2) + c - πc/12))`. -/
theorem eq19_log {L β : ℝ} (hβ : 0 < β) (hL : β ≤ L) :
    0 ≤ Real.log (F.Zstrip L β) - π * 𝒞.c * L / (6 * β) - 2 * Real.log (F.zB β) ∧
    Real.log (F.Zstrip L β) - π * 𝒞.c * L / (6 * β) - 2 * Real.log (F.zB β)
      ≤ Real.exp (2 * (𝒞.I3 + 𝒞.c - π * 𝒞.c / 12))
          * Real.exp (-(2 * π * (L / β - 1) * 𝒞.gap)) := by
  sorry

/-- **Eq. (1)** (Sec. S2): the boundary entropy is half of the strip entropy minus the bulk
entropy density, in the limit of a long strip:
`s_B(T) = ½ lim_{L→∞} [S_BB(L,T) - (πc/3) L T]`. -/
theorem eq1 {T : ℝ} (hT : 0 < T) :
    Tendsto (fun L => (1 / 2 : ℝ) * (F.SBB L T - π * 𝒞.c / 3 * L * T)) atTop (𝓝 (F.sB T)) := by
  sorry

/-- Sec. S5: `log z_B` is twice continuously differentiable. -/
theorem contDiffOn_log_zB : ContDiffOn ℝ 2 (fun β => Real.log (F.zB β)) (Set.Ioi 0) := by
  sorry

/-- `C_B(T) = β² ∂_β² log z_B(β)` at `β = 1/T`. -/
theorem CB_eq {T : ℝ} (hT : 0 < T) :
    F.CB T = (1 / T) ^ 2 * iteratedDeriv 2 (fun β => Real.log (F.zB β)) (1 / T) := by
  sorry

theorem CB_nonneg {T : ℝ} (hT : 0 < T) : 0 ≤ F.CB T := by
  sorry

/-- **Sec. S5**: the boundary heat capacity vanishes at low temperature,
`C_B(T) = β² ∂_β² log z_B(β) → 0` as `T ↓ 0`. -/
theorem tendsto_CB : Tendsto F.CB (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- **Eq. (4)**: `0 ≤ s_B(T₀) - s_B(0) = ∫₀^{T₀} C_B(T)/T dT ≤ s_B(T₀) + I⁽³⁾(1/2) + c`. -/
theorem eq4 {T0 : ℝ} (hT0 : 0 < T0) :
    0 ≤ F.sB T0 - F.s0 ∧
    IntervalIntegrable (fun T => F.CB T / T) volume 0 T0 ∧
    F.sB T0 - F.s0 = ∫ T in (0 : ℝ)..T0, F.CB T / T ∧
    F.sB T0 - F.s0 ≤ F.sB T0 + 𝒞.I3 + 𝒞.c := by
  sorry

/-- "An infinite sequence of crossovers is therefore possible only if the entropy lost per
crossover tends to zero": along any decreasing sequence of temperatures the entropy losses are
nonnegative, summable (with total at most `s_B(T₀) + I⁽³⁾(1/2) + c`) and tend to zero. -/
theorem crossover_losses (Tseq : ℕ → ℝ) (hpos : ∀ k, 0 < Tseq k) (hanti : Antitone Tseq) :
    (∀ k, 0 ≤ F.sB (Tseq k) - F.sB (Tseq (k + 1))) ∧
    Summable (fun k => F.sB (Tseq k) - F.sB (Tseq (k + 1))) ∧
    ∑' k, (F.sB (Tseq k) - F.sB (Tseq (k + 1))) ≤ F.sB (Tseq 0) + 𝒞.I3 + 𝒞.c ∧
    Tendsto (fun k => F.sB (Tseq k) - F.sB (Tseq (k + 1))) atTop (𝓝 0) := by
  sorry

end BoundaryFlow

end ImpurityBound

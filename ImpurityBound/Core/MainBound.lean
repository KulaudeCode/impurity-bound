import Mathlib
import ImpurityBound.Core.VacuumAmplitude
import ImpurityBound.Thermo.Abstract
import ImpurityBound.Analysis.LogConvex

/-!
# The main theorem: Eqs. (8), (9), (10) and (3)

* `sB_eq` — Eq. (8): `s_B(T) = (1 - β∂_β) log z_B(β)`.
* `eq9` — Eq. (9): `½ F_BB(L,T) ≤ e_B ≤ F_B(T) + T s_B(T)`.
* `eq10` — Eq. (10): `s_B(T) ≥ [F_BB(L,T)/2 - F_B(T)]/T = log a₀(u) - πcu/12`, `u = LT`.
* `main_bound` — Eq. (3), first line: `s_B(T) ≥ -I⁽³⁾(1/2) - c` at every temperature.
* `main_bound_cross_ratio` — Eq. (3), second line:
  `-I⁽³⁾(1/2) - c ≥ -I⁽³⁾(x) - c + (2c/9) log(2x)` for `0 < x < 1`.
* `conformal_boundary_bound` — `g_B ≥ exp[-I⁽³⁾(1/2) - c]` for a conformal boundary.
-/

open scoped InnerProductSpace ContDiff ComplexConjugate
open Real Filter Topology MeasureTheory

namespace ImpurityBound

namespace BoundaryFlow

variable {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞)

/-- `F_B` is differentiable at every `T > 0`. -/
theorem differentiableAt_FB {T : ℝ} (hT : 0 < T) : DifferentiableAt ℝ F.FB T := by
  sorry

/-- Eq. (8): `s_B(T) = -F_B'(T) = (1 - β∂_β) log z_B(β)` at `β = 1/T`. -/
theorem sB_eq {T : ℝ} (hT : 0 < T) :
    F.sB T = Real.log (F.zB (1 / T))
      - (1 / T) * deriv (fun β => Real.log (F.zB β)) (1 / T) := by
  sorry

/-- The closed-channel vacuum bounds `F_B` below by half the strip free energy:
`½ F_BB(L,T) ≤ F_B(T) - πcLT²/12 ≤ F_B(T)`. -/
theorem half_FBB_le_FB {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    F.FBB L T / 2 ≤ F.FB T - π * 𝒞.c * L * T ^ 2 / 12 ∧ F.FBB L T / 2 ≤ F.FB T := by
  sorry

/-- At fixed `L` the strip free energy increases upon cooling (nonnegative Gibbs entropy). -/
theorem FBB_antitoneOn {L : ℝ} (hL : 0 < L) : AntitoneOn (F.FBB L) (Set.Ioi 0) := by
  sorry

/-- Eq. (9): `F_B` has a finite zero-temperature limit `e_B`, and
`½ F_BB(L,T) ≤ e_B ≤ F_B(T) + T s_B(T)` for every `L, T > 0`. -/
theorem eq9 : ∃ eB : ℝ, Tendsto F.FB (𝓝[>] 0) (𝓝 eB) ∧
    ∀ L T : ℝ, 0 < L → 0 < T → F.FBB L T / 2 ≤ eB ∧ eB ≤ F.FB T + T * F.sB T := by
  sorry

/-- Eq. (10): `s_B(T) ≥ [F_BB(L,T)/2 - F_B(T)]/T = log a₀(u) - πcu/12` with `u = LT`. -/
theorem eq10 {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    (F.FBB L T / 2 - F.FB T) / T ≤ F.sB T ∧
    (F.FBB L T / 2 - F.FB T) / T = Real.log (F.a0 (1 / T) (L * T)) - π * 𝒞.c * (L * T) / 12 := by
  sorry

/-- **Eq. (3), first line.**  At every temperature the boundary entropy obeys
`s_B(T) ≥ -I⁽³⁾(1/2) - c`. -/
theorem main_bound {T : ℝ} (hT : 0 < T) : -𝒞.I3 - 𝒞.c ≤ F.sB T := by
  sorry

/-- For a conformal boundary (`z_B(β) = g_B` for all `β`), `s_B = log g_B`. -/
theorem sB_of_conformal {g : ℝ} (hg : ∀ β : ℝ, 0 < β → F.zB β = g) {T : ℝ} (hT : 0 < T) :
    F.sB T = Real.log g := by
  sorry

/-- "For a conformal boundary it gives `g_B ≥ exp[-I⁽³⁾(1/2) - c]`." -/
theorem conformal_boundary_bound {g : ℝ} (hg : ∀ β : ℝ, 0 < β → F.zB β = g) :
    Real.exp (-𝒞.I3 - 𝒞.c) ≤ g := by
  sorry

end BoundaryFlow

namespace TwistData

variable {𝒞 : BulkCFT} (W : TwistData 𝒞)

/-- `I⁽³⁾(x)` lies above its tangent at `x = 1/2` (in `log x`), whose slope `2c/9` is fixed by
crossing: `I⁽³⁾(x) ≥ I⁽³⁾(1/2) + (2c/9) log(2x)`. -/
theorem tangent_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    𝒞.I3 + 2 * 𝒞.c / 9 * Real.log (2 * x) ≤ W.I3fun x := by
  sorry

/-- **Eq. (3), second line.** -/
theorem main_bound_cross_ratio {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -W.I3fun x - 𝒞.c + 2 * 𝒞.c / 9 * Real.log (2 * x) ≤ -𝒞.I3 - 𝒞.c := by
  sorry

end TwistData

/-- **Eq. (3).**  For every `T > 0` and `0 < x < 1`:
`s_B(T) ≥ -I⁽³⁾(1/2) - c ≥ -I⁽³⁾(x) - c + (2c/9) log(2x)`. -/
theorem main_theorem {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞) (W : TwistData 𝒞)
    {T x : ℝ} (hT : 0 < T) (hx0 : 0 < x) (hx1 : x < 1) :
    -𝒞.I3 - 𝒞.c ≤ F.sB T ∧
    -W.I3fun x - 𝒞.c + 2 * 𝒞.c / 9 * Real.log (2 * x) ≤ -𝒞.I3 - 𝒞.c := by
  sorry

end ImpurityBound

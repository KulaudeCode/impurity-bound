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

## Proofs

Every statement is deduced from the hypotheses bundled in `BulkCFT`, `BoundaryFlow`, `TwistData`
(`Core/Setup.lean`) and from the results of `Core/VacuumAmplitude.lean`:

* Eq. (8) is the chain rule for `F_B(T) = -T log z_B(1/T)`, using `z_B > 0` and the
  differentiability of `z_B` (`MainBound.hasDerivAt_FB`).
* "The closed-channel vacuum bounds `F_B(T)` below by half the strip free energy": the logarithm
  of Eq. (6) gives `½ F_BB(L,T) - F_B(T) = T [log a₀(u) - πcu/12]`
  (`MainBound.half_FBB_sub_FB`), and `a₀ ≤ 1`, `c ≥ 0`.
* "At fixed `L` the latter increases upon cooling because the strip has nonnegative Gibbs
  entropy": `freeEnergy_antitoneOn`.
* Eq. (9) and the inequality of Eq. (10): `tangent_bracket_all`, `entropy_ge_of_tangent_bracket`
  (thermal g-theorem `F.g_theorem`).
* Eq. (3), first line: Eq. (10) on the square strip `L = β` (`u = 1`) and Eq. (17).
* Eq. (3), second line: `mutualInfo_tangent_bound` (log-convexity of the positive `x`-expansion
  and crossing).
-/

open scoped InnerProductSpace ContDiff ComplexConjugate
open Real Filter Topology MeasureTheory

namespace ImpurityBound

namespace BoundaryFlow

variable {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞)

/-! ### Auxiliary lemmas

They live in the sub-namespace `BoundaryFlow.MainBound`, so that their names cannot collide with
lemmas of the neighbouring modules. -/

namespace MainBound

/-- `z_B` is differentiable at every `β > 0` (the field `zB_differentiable`, restated for the
definition `F.zB`). -/
theorem differentiableAt_zB {β : ℝ} (hβ : 0 < β) : DifferentiableAt ℝ F.zB β :=
  F.zB_differentiable β hβ

/-- `log z_B` is differentiable at every `β > 0` (because `z_B > 0`). -/
theorem differentiableAt_log_zB {β : ℝ} (hβ : 0 < β) :
    DifferentiableAt ℝ (fun b => Real.log (F.zB b)) β :=
  (differentiableAt_zB F hβ).log (F.zB_pos hβ).ne'

/-- The derivative of the boundary free energy `F_B(T) = -T log z_B(1/T)`:
`F_B'(T) = -(1 - β∂_β) log z_B(β)` at `β = 1/T`. -/
theorem hasDerivAt_FB {T : ℝ} (hT : 0 < T) :
    HasDerivAt F.FB
      (-(Real.log (F.zB (1 / T))
          - (1 / T) * deriv (fun β => Real.log (F.zB β)) (1 / T))) T := by
  have hβ : 0 < 1 / T := one_div_pos.2 hT
  have hlog : HasDerivAt (fun β => Real.log (F.zB β))
      (deriv (fun β => Real.log (F.zB β)) (1 / T)) (1 / T) :=
    (differentiableAt_log_zB F hβ).hasDerivAt
  have hinv : HasDerivAt (fun T : ℝ => 1 / T) (-(T ^ 2)⁻¹) T := by
    simpa [one_div] using hasDerivAt_inv hT.ne'
  have hcomp : HasDerivAt (fun T : ℝ => Real.log (F.zB (1 / T)))
      (deriv (fun β => Real.log (F.zB β)) (1 / T) * -(T ^ 2)⁻¹) T :=
    hlog.comp T hinv
  have hprod := (hasDerivAt_id' T).fun_neg.mul hcomp
  have hT0 : T ≠ 0 := hT.ne'
  show HasDerivAt (fun T : ℝ => -T * Real.log (F.zB (1 / T))) _ T
  convert hprod using 1
  field_simp
  ring

/-- `log Z(L, β) = πcL/(6β) + 2 log ‖e^{-πLD/β}|B_β⟩‖` (the logarithm of Eq. (6)). -/
theorem log_Zstrip {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    Real.log (F.Zstrip L β)
      = π * 𝒞.c * L / (6 * β) + 2 * Real.log ‖F.ψt β (L / β)‖ := by
  have hpos : 0 < ‖F.ψt β (L / β)‖ := F.norm_ψt_pos hβ (div_pos hL hβ)
  rw [F.eq6 hL hβ, Real.log_mul (Real.exp_pos _).ne' (pow_pos hpos 2).ne', Real.log_exp,
    Real.log_pow]
  norm_num

/-- The equality in Eq. (10), before dividing by `T` (it is Eq. (7) in logarithmic form):
`½ F_BB(L,T) - F_B(T) = T [log a₀(u) - πcu/12]` with `u = LT`, `β = 1/T`. -/
theorem half_FBB_sub_FB {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    F.FBB L T / 2 - F.FB T
      = T * (Real.log (F.a0 (1 / T) (L * T)) - π * 𝒞.c * (L * T) / 12) := by
  have hβ : 0 < 1 / T := one_div_pos.2 hT
  have hu : 0 < L * T := mul_pos hL hT
  have hLT : L / (1 / T) = L * T := by field_simp
  have h1 := log_Zstrip F hL hβ
  rw [hLT] at h1
  have h2 : Real.log (F.a0 (1 / T) (L * T))
      = Real.log (F.zB (1 / T)) - Real.log ‖F.ψt (1 / T) (L * T)‖ := by
    rw [a0, Real.log_div (F.zB_pos hβ).ne' (F.norm_ψt_pos hβ hu).ne']
  have hT0 : T ≠ 0 := hT.ne'
  rw [FBB, FB, h1, h2]
  field_simp
  ring

/-- The vacuum fraction is at most one: `log a₀(u) ≤ 0`. -/
theorem log_a0_nonpos {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) : Real.log (F.a0 β u) ≤ 0 :=
  Real.log_nonpos (F.a0_pos hβ hu).le (F.a0_le_one hβ hu)

end MainBound

/-! ### Eqs. (8)–(10) and the first line of Eq. (3) -/

/-- `F_B` is differentiable at every `T > 0`. -/
theorem differentiableAt_FB {T : ℝ} (hT : 0 < T) : DifferentiableAt ℝ F.FB T :=
  (MainBound.hasDerivAt_FB F hT).differentiableAt

/-- Eq. (8): `s_B(T) = -F_B'(T) = (1 - β∂_β) log z_B(β)` at `β = 1/T`. -/
theorem sB_eq {T : ℝ} (hT : 0 < T) :
    F.sB T = Real.log (F.zB (1 / T))
      - (1 / T) * deriv (fun β => Real.log (F.zB β)) (1 / T) := by
  rw [sB, (MainBound.hasDerivAt_FB F hT).deriv, neg_neg]

/-- The closed-channel vacuum bounds `F_B` below by half the strip free energy:
`½ F_BB(L,T) ≤ F_B(T) - πcLT²/12 ≤ F_B(T)`. -/
theorem half_FBB_le_FB {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    F.FBB L T / 2 ≤ F.FB T - π * 𝒞.c * L * T ^ 2 / 12 ∧ F.FBB L T / 2 ≤ F.FB T := by
  have hβ : 0 < 1 / T := one_div_pos.2 hT
  have hu : 0 < L * T := mul_pos hL hT
  have h1 := MainBound.half_FBB_sub_FB F hL hT
  have h2 : T * Real.log (F.a0 (1 / T) (L * T)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hT.le (MainBound.log_a0_nonpos F hβ hu)
  have h3 : 0 ≤ π * 𝒞.c * L * T ^ 2 / 12 := by
    have := 𝒞.c_nonneg
    positivity
  have h4 : F.FBB L T / 2 ≤ F.FB T - π * 𝒞.c * L * T ^ 2 / 12 := by
    have h5 : T * (Real.log (F.a0 (1 / T) (L * T)) - π * 𝒞.c * (L * T) / 12)
        = T * Real.log (F.a0 (1 / T) (L * T)) - π * 𝒞.c * L * T ^ 2 / 12 := by ring
    rw [h5] at h1
    linarith
  exact ⟨h4, by linarith⟩

/-- At fixed `L` the strip free energy increases upon cooling (nonnegative Gibbs entropy). -/
theorem FBB_antitoneOn {L : ℝ} (hL : 0 < L) : AntitoneOn (F.FBB L) (Set.Ioi 0) := by
  have := F.κ_nonempty L
  have h := freeEnergy_antitoneOn (E := F.E L) (fun β hβ => F.summable_gibbs L β hL hβ)
  have he : F.FBB L = fun T => -T * Real.log (laplaceSum 1 (F.E L) (1 / T)) := by
    funext T
    rw [FBB, Zstrip, laplaceSum_one]
  rw [he]
  exact h

/-- Eq. (9): `F_B` has a finite zero-temperature limit `e_B`, and
`½ F_BB(L,T) ≤ e_B ≤ F_B(T) + T s_B(T)` for every `L, T > 0`. -/
theorem eq9 : ∃ eB : ℝ, Tendsto F.FB (𝓝[>] 0) (𝓝 eB) ∧
    ∀ L T : ℝ, 0 < L → 0 < T → F.FBB L T / 2 ≤ eB ∧ eB ≤ F.FB T + T * F.sB T :=
  tangent_bracket_all F.FB F.FBB F.g_theorem (fun _ hL => F.FBB_antitoneOn hL)
    (fun _ _ hL hT => (F.half_FBB_le_FB hL hT).2) (fun _ hT => F.differentiableAt_FB hT)

/-- Eq. (10): `s_B(T) ≥ [F_BB(L,T)/2 - F_B(T)]/T = log a₀(u) - πcu/12` with `u = LT`. -/
theorem eq10 {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    (F.FBB L T / 2 - F.FB T) / T ≤ F.sB T ∧
    (F.FBB L T / 2 - F.FB T) / T = Real.log (F.a0 (1 / T) (L * T)) - π * 𝒞.c * (L * T) / 12 := by
  refine ⟨?_, ?_⟩
  · exact entropy_ge_of_tangent_bracket F.FB (F.FBB L) F.g_theorem (F.FBB_antitoneOn hL)
      (fun _ hT' => (F.half_FBB_le_FB hL hT').2) hT (F.differentiableAt_FB hT)
  · rw [MainBound.half_FBB_sub_FB F hL hT, mul_div_cancel_left₀ _ hT.ne']

/-- **Eq. (3), first line.**  At every temperature the boundary entropy obeys
`s_B(T) ≥ -I⁽³⁾(1/2) - c`. -/
theorem main_bound {T : ℝ} (hT : 0 < T) : -𝒞.I3 - 𝒞.c ≤ F.sB T := by
  have hβ : 0 < 1 / T := one_div_pos.2 hT
  -- Eq. (10) on the square strip `L = β`, i.e. `u = LT = 1`
  obtain ⟨h1, h2⟩ := F.eq10 hβ hT
  have hu : 1 / T * T = 1 := by field_simp
  rw [hu] at h2
  rw [h2] at h1
  -- Eq. (17)
  have h3 := F.eq17 hβ
  linarith

/-- For a conformal boundary (`z_B(β) = g_B` for all `β`), `s_B = log g_B`. -/
theorem sB_of_conformal {g : ℝ} (hg : ∀ β : ℝ, 0 < β → F.zB β = g) {T : ℝ} (hT : 0 < T) :
    F.sB T = Real.log g := by
  have hev : F.FB =ᶠ[𝓝 T] fun t => -t * Real.log g := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    rw [FB, hg (1 / t) (one_div_pos.2 ht)]
  have hd : HasDerivAt (fun t : ℝ => -t * Real.log g) (-Real.log g) T := by
    simpa using (hasDerivAt_id' T).fun_neg.mul_const (Real.log g)
  rw [sB, hev.deriv_eq, hd.deriv, neg_neg]

/-- "For a conformal boundary it gives `g_B ≥ exp[-I⁽³⁾(1/2) - c]`." -/
theorem conformal_boundary_bound {g : ℝ} (hg : ∀ β : ℝ, 0 < β → F.zB β = g) :
    Real.exp (-𝒞.I3 - 𝒞.c) ≤ g := by
  have hgpos : 0 < g := by
    rw [← hg 1 one_pos]
    exact F.zB_pos one_pos
  have h := F.main_bound one_pos
  rw [F.sB_of_conformal hg one_pos] at h
  calc Real.exp (-𝒞.I3 - 𝒞.c) ≤ Real.exp (Real.log g) := Real.exp_le_exp.2 h
    _ = g := Real.exp_log hgpos

end BoundaryFlow

namespace TwistData

variable {𝒞 : BulkCFT} (W : TwistData 𝒞)

/-- `I⁽³⁾(x)` lies above its tangent at `x = 1/2` (in `log x`), whose slope `2c/9` is fixed by
crossing: `I⁽³⁾(x) ≥ I⁽³⁾(1/2) + (2c/9) log(2x)`. -/
theorem tangent_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    𝒞.I3 + 2 * 𝒞.c / 9 * Real.log (2 * x) ≤ W.I3fun x := by
  have h := mutualInfo_tangent_bound W.I3fun 𝒞.c W.coeff W.expo W.coeff_nonneg W.expansion
    W.crossing hx0 hx1
  rwa [W.I3fun_half] at h

/-- **Eq. (3), second line.** -/
theorem main_bound_cross_ratio {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -W.I3fun x - 𝒞.c + 2 * 𝒞.c / 9 * Real.log (2 * x) ≤ -𝒞.I3 - 𝒞.c := by
  have h := W.tangent_bound hx0 hx1
  linarith

end TwistData

/-- **Eq. (3).**  For every `T > 0` and `0 < x < 1`:
`s_B(T) ≥ -I⁽³⁾(1/2) - c ≥ -I⁽³⁾(x) - c + (2c/9) log(2x)`. -/
theorem main_theorem {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞) (W : TwistData 𝒞)
    {T x : ℝ} (hT : 0 < T) (hx0 : 0 < x) (hx1 : x < 1) :
    -𝒞.I3 - 𝒞.c ≤ F.sB T ∧
    -W.I3fun x - 𝒞.c + 2 * 𝒞.c / 9 * Real.log (2 * x) ≤ -𝒞.I3 - 𝒞.c :=
  ⟨F.main_bound hT, W.main_bound_cross_ratio hx0 hx1⟩

end ImpurityBound

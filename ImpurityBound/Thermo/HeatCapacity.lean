import Mathlib
import ImpurityBound.Analysis.DiscreteLaplace
import ImpurityBound.Analysis.CenteredDifference
import ImpurityBound.Thermo.HeatCapacity.UniformLimit
import ImpurityBound.Thermo.HeatCapacity.Core

/-!
# Vanishing of the boundary heat capacity (Sec. S5, module M15)

This file formalizes Sec. S5 ("Vanishing of the boundary heat capacity") of the paper
*Bulk Entanglement Bounds Quantum Impurity Entropy from Below*, i.e. the claim of the main text
(after Eq. (19)) that `log z_B` is twice continuously differentiable and that the boundary heat
capacity `C_B(T) = β² ∂_β² log z_B(β)` tends to zero as `T ↓ 0`.

## Setting

* `E L : κ L → ℝ` is the spectrum of the strip Hamiltonian `H_BB(L)` of width `L`, with finite
  Gibbs trace `Z(L, β) = ∑ₙ e^{-β Eₙ(L)}` for every `β > 0` (hypothesis `hS`);
* `J β = 2 log z_B(β)`, with the boundary energy normalised to `e_B = 0` ("Set `e_B = 0`");
* hypothesis `h19` is Eq. (19) in logarithmic form, with the prefactor bounded uniformly in `β`
  by Eq. (17): for `0 < β ≤ L`
  `0 ≤ log Z(L, β) - π c L / (6β) - J(β) ≤ K e^{-2π (L/β - 1) Δ₁}`  (`Δ₁ = gap > 0`);
* hypothesis `hlim` is Eq. (18) with `e_B = 0`: `J(β) → 2 s_B(0) = Jinf` as `β → ∞`.

## Result

`ImpurityBound.heat_capacity_vanishes`: under these hypotheses `J` is `C²` on `(0, ∞)` and
`β² J''(β) → 0` as `β → ∞` (that is, `J''(1) = 2 C_B(1/β₀) → 0` in the rescaled variable
`w = β/β₀` of the paper).

## Proof (following Sec. S5 step by step)

Fix `β₀ > 0` and rescale `β = β₀ w`.  With `J_m(w) = log Z(mβ₀, β₀ w) - π c m / (6w)`, Eq. (S5),
the hypotheses of the scale-free core (`HeatCapacity.Hyp`, file `HeatCapacity/Core.lean`) hold
(`HeatCapacity.hyp_of_eq19`): smoothness of `log Z` and the third-cumulant bound
`|∂_w³ log Z(L, β₀ w)| ≤ (48/δ³) [Z(L, β₀(w-δ)) + Z(L, β₀(w+δ))] / Z(L, β₀ w)` come from module
M04 (`DiscreteLaplace`), and Eq. (19) at `L = mβ₀`, `β = β₀ w` gives
`0 ≤ J_m(w) - J(β₀ w) ≤ K e^{-2π(m/w - 1)Δ₁}`.  The core then yields

* `J(β₀ ·)` is `C²` on `(7/8, 9/8)` (uniform limit of the `J_m''`, files
  `HeatCapacity/UniformLimit.lean` and `HeatCapacity/Core.lean`), hence `J` is `C²` near `β₀`;
* `|∂_w² J(β₀ w)|_{w=1}| ≤ 256 s e^{2δm/3} + tailBound m` for every `m ≥ 4`, where
  `s = sup_{1/2 ≤ w ≤ 3/2} |J(β₀ w) - Jinf| → 0` as `β₀ → ∞` and `tailBound m = O(m³ e^{-δm/3})`
  does not depend on `β₀` (for `β₀` large enough that `|J - Jinf| ≤ 1` on `[β₀/2, ∞)`).

Since `∂_w² J(β₀ w)|_{w=1} = β₀² J''(β₀)`, letting first `β₀ → ∞` and then `m → ∞` proves the
claim.

Nothing is weakened with respect to the blueprint statement.  The centered-difference step is
`h = e^{-δm/3}/8` instead of the paper's `h = e^{-δm/3}` (so that the step stays inside
`[3/4, 5/4]` for every `m ≥ 4`, not only for large `m`); this only changes constants.
-/

open Set Filter Topology
open scoped ContDiff

namespace ImpurityBound

namespace HeatCapacity

/-- The second derivative in the rescaled variable `β = β₀ w` of Sec. S5:
`∂_w² J(β₀ w) = β₀² J''(β₀ w)` (no differentiability hypothesis is needed). -/
theorem iteratedDeriv_two_comp_const_mul (J : ℝ → ℝ) (β₀ w : ℝ) :
    iteratedDeriv 2 (fun w => J (β₀ * w)) w = β₀ ^ 2 * iteratedDeriv 2 J (β₀ * w) := by
  rw [iteratedDeriv_two_eq, iteratedDeriv_two_eq]
  have h1 : deriv (fun w => J (β₀ * w)) = fun w => β₀ * deriv J (β₀ * w) := by
    funext x
    rw [deriv_comp_mul_left β₀ J x, smul_eq_mul]
  rw [h1, deriv_const_mul_field, deriv_comp_mul_left β₀ (deriv J) w, smul_eq_mul]
  ring

section

variable {κ : ℝ → Type*} {E : (L : ℝ) → κ L → ℝ} [∀ L, Nonempty (κ L)] {J : ℝ → ℝ}
  {c K gap : ℝ}

/-- The strip partition functions satisfy the hypotheses of the scale-free core of Sec. S5:
for `β₀ > 0`, the family `G m w = log Z(mβ₀, β₀ w)` and `f w = J(β₀ w)` satisfy
`HeatCapacity.Hyp`.  Smoothness and the third-cumulant bound are M04; the approximation property
is Eq. (19) at `L = mβ₀`, `β = β₀ w`. -/
theorem hyp_of_eq19
    (hS : ∀ L, 0 < L → ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E L n))))
    (hgap : 0 < gap)
    (h19 : ∀ L β, 0 < β → β ≤ L →
      0 ≤ Real.log (∑' n, Real.exp (-(β * E L n))) - Real.pi * c * L / (6 * β) - J β ∧
      Real.log (∑' n, Real.exp (-(β * E L n))) - Real.pi * c * L / (6 * β) - J β
        ≤ K * Real.exp (-(2 * Real.pi * (L / β - 1) * gap)))
    {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    Hyp (fun (m : ℕ) (w : ℝ) => Real.log (laplaceSum 1 (E (m * β₀)) (β₀ * w)))
      (fun w => J (β₀ * w)) c K gap := by
  have hL : ∀ m : ℕ, 4 ≤ m → 0 < (m : ℝ) * β₀ := fun m hm => by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_pos (by linarith) hβ₀
  refine ⟨hgap, fun m hm => ?_, fun m hm w δ hδ hw => ?_, fun m hm w hw => ?_⟩
  · exact contDiffOn_log_laplaceSum_const_mul DiscreteLaplace.one_weight_nonneg
      (DiscreteLaplace.one_weight_summable (hS _ (hL m hm))) DiscreteLaplace.one_weight_pos hβ₀
  · have hsum := DiscreteLaplace.one_weight_summable (hS _ (hL m hm))
    have h := abs_iteratedDeriv_three_log_laplaceSum_const_mul_le
      DiscreteLaplace.one_weight_nonneg hsum DiscreteLaplace.one_weight_pos hβ₀ hδ hw
    have hpos : ∀ x, 0 < x → 0 < laplaceSum 1 (E (m * β₀)) (β₀ * x) := fun x hx =>
      laplaceSum_pos DiscreteLaplace.one_weight_nonneg hsum DiscreteLaplace.one_weight_pos
        (mul_pos hβ₀ hx)
    show |iteratedDeriv 3 (fun w => Real.log (laplaceSum 1 (E (m * β₀)) (β₀ * w))) w| ≤
      48 / δ ^ 3 * (Real.exp (Real.log (laplaceSum 1 (E (m * β₀)) (β₀ * (w - δ)))) +
        Real.exp (Real.log (laplaceSum 1 (E (m * β₀)) (β₀ * (w + δ))))) /
        Real.exp (Real.log (laplaceSum 1 (E (m * β₀)) (β₀ * w)))
    rw [Real.exp_log (hpos _ (by linarith)), Real.exp_log (hpos _ (by linarith)),
      Real.exp_log (hpos _ (by linarith))]
    exact h
  · have hw0 : 0 < w := by linarith [hw.1]
    have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hwm : w ≤ m := by linarith [hw.2]
    have hle : β₀ * w ≤ m * β₀ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hwm hβ₀.le
    have h := h19 (m * β₀) (β₀ * w) (mul_pos hβ₀ hw0) hle
    have e1 : Real.pi * c * (m * β₀) / (6 * (β₀ * w)) = Real.pi * c * m / (6 * w) := by
      field_simp
    have e2 : (m * β₀) / (β₀ * w) = m / w := by
      field_simp
    rw [e1, e2, ← laplaceSum_one] at h
    exact h

end

end HeatCapacity

/-- **Sec. S5: the boundary heat capacity vanishes at low temperature.**

`J β = 2 log z_B(β)` (boundary energy normalised, `e_B = 0`), `E L` the spectrum of the strip of
width `L`.  Hypothesis `h19` is Eq. (19) in logarithmic form with the prefactor bounded uniformly
(Eq. (17)); `hlim` is Eq. (18) (`J → 2 s_B(0)`).  Conclusion: `J` is `C²` on `(0, ∞)` and
`β² J''(β) → 0` as `β → ∞`, i.e. `C_B(T) = β² ∂_β² log z_B(β) → 0` as `T ↓ 0`. -/
theorem heat_capacity_vanishes (κ : ℝ → Type*) (E : (L : ℝ) → κ L → ℝ) [∀ L, Nonempty (κ L)]
    (hS : ∀ L, 0 < L → ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E L n))))
    (J : ℝ → ℝ) (c K gap Jinf : ℝ) (hgap : 0 < gap)
    (h19 : ∀ L β, 0 < β → β ≤ L →
      0 ≤ Real.log (∑' n, Real.exp (-(β * E L n))) - Real.pi * c * L / (6 * β) - J β ∧
      Real.log (∑' n, Real.exp (-(β * E L n))) - Real.pi * c * L / (6 * β) - J β
        ≤ K * Real.exp (-(2 * Real.pi * (L / β - 1) * gap)))
    (hlim : Tendsto J atTop (𝓝 Jinf)) :
    ContDiffOn ℝ 2 J (Set.Ioi 0) ∧ Tendsto (fun β => β ^ 2 * iteratedDeriv 2 J β) atTop (𝓝 0) := by
  have hyp : ∀ β₀ : ℝ, 0 < β₀ →
      HeatCapacity.Hyp (fun (m : ℕ) (w : ℝ) => Real.log (laplaceSum 1 (E (m * β₀)) (β₀ * w)))
        (fun w => J (β₀ * w)) c K gap :=
    fun β₀ hβ₀ => HeatCapacity.hyp_of_eq19 hS hgap h19 hβ₀
  constructor
  · -- `J` is `C²` near every `β₀ > 0`
    intro β₀ hβ₀
    have hβ₀' : (0 : ℝ) < β₀ := hβ₀
    have h1 : ContDiffAt ℝ 2 (fun w => J (β₀ * w)) (β₀ / β₀) := by
      rw [div_self hβ₀'.ne']
      exact (hyp β₀ hβ₀').contDiffOn.contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))
    have h2 : ContDiffAt ℝ 2 (fun β : ℝ => β / β₀) β₀ := contDiffAt_id.div_const β₀
    have h3 : ContDiffAt ℝ 2 ((fun w => J (β₀ * w)) ∘ fun β : ℝ => β / β₀) β₀ :=
      ContDiffAt.comp β₀ h1 h2
    have e : ((fun w => J (β₀ * w)) ∘ fun β : ℝ => β / β₀) = J := by
      funext β
      simp only [Function.comp]
      rw [mul_div_cancel₀ _ hβ₀'.ne']
    rw [e] at h3
    exact h3.contDiffWithinAt
  · -- `β² J''(β) → 0`
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- choose `m` with a small tail (uniformly in `β₀`)
    have hT := HeatCapacity.tendsto_tailBound c K 2 hgap
    obtain ⟨m, hm4, hTm⟩ : ∃ m : ℕ, 4 ≤ m ∧ HeatCapacity.tailBound c K gap 2 m < ε / 2 := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hT).2 (ε / 2) (by positivity))
      exact ⟨max N 4, le_max_right _ _, hN _ (le_max_left _ _)⟩
    have hr0 : 0 < HeatCapacity.rate gap ^ (2 * m) := pow_pos (HeatCapacity.rate_pos gap) _
    -- then choose `β₀` large: `|J - Jinf| ≤ s` on `[β₀/2, ∞)`
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ 256 * s / HeatCapacity.rate gap ^ (2 * m) = ε / 2 := by
      refine ⟨ε / 2 * HeatCapacity.rate gap ^ (2 * m) / 256, by positivity, ?_⟩
      field_simp
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hlim) 1 one_pos
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hlim) s hs0
    refine ⟨max 1 (max (2 * N₁) (2 * N₂)), fun β₀ hβ => ?_⟩
    have hβ1 : 1 ≤ β₀ := le_trans (le_max_left _ _) hβ
    have hβN1 : 2 * N₁ ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
    have hβN2 : 2 * N₂ ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
    have hβ₀ : 0 < β₀ := by linarith
    have hhalf : ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), β₀ / 2 ≤ β₀ * w := fun w hw => by
      nlinarith [mul_le_mul_of_nonneg_left hw.1 hβ₀.le]
    have hJ1 : ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), |J (β₀ * w) - Jinf| < 1 := fun w hw => by
      have h := hN₁ (β₀ * w) (by linarith [hhalf w hw])
      rwa [Real.dist_eq] at h
    have hJ2 : ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), |J (β₀ * w) - Jinf| ≤ s := fun w hw => by
      have h := hN₂ (β₀ * w) (by linarith [hhalf w hw])
      rw [Real.dist_eq] at h
      exact h.le
    have hSosc : ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ w' ∈ Icc (1 / 2 : ℝ) (3 / 2),
        J (β₀ * w') - J (β₀ * w) ≤ 2 := by
      intro w hw w' hw'
      have a := abs_lt.1 (hJ1 w hw)
      have b := abs_lt.1 (hJ1 w' hw')
      linarith
    have key := (hyp β₀ hβ₀).abs_iteratedDeriv_two_le hSosc hJ2 hm4
    rw [HeatCapacity.iteratedDeriv_two_comp_const_mul, mul_one, hs] at key
    rw [Real.dist_eq, sub_zero]
    linarith

/-- Consistency check (non-vacuity of the hypotheses of `heat_capacity_vanishes`): they hold for
the trivial theory with a single state of zero energy for every width (`Z = 1`, `c = 0`, `J = 0`,
`K = 0`).  (For a model with `c ≠ 0` the hypothesis `h19` is the physical input Eq. (19).) -/
example :
    ∃ (κ : ℝ → Type) (E : (L : ℝ) → κ L → ℝ) (_ : ∀ L, Nonempty (κ L)) (J : ℝ → ℝ)
      (c K gap Jinf : ℝ),
      (∀ L, 0 < L → ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E L n)))) ∧ 0 < gap ∧
      (∀ L β, 0 < β → β ≤ L →
        0 ≤ Real.log (∑' n, Real.exp (-(β * E L n))) - Real.pi * c * L / (6 * β) - J β ∧
        Real.log (∑' n, Real.exp (-(β * E L n))) - Real.pi * c * L / (6 * β) - J β
          ≤ K * Real.exp (-(2 * Real.pi * (L / β - 1) * gap))) ∧
      Tendsto J atTop (𝓝 Jinf) := by
  refine ⟨fun _ => Unit, fun _ _ => 0, fun _ => ⟨()⟩, fun _ => 0, 0, 0, 1, 0,
    fun L _ β _ => (hasSum_fintype _).summable, one_pos, fun L β _ _ => ?_, tendsto_const_nhds⟩
  simp

end ImpurityBound

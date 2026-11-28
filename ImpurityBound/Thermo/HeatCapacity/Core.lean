import Mathlib
import ImpurityBound.Analysis.CenteredDifference
import ImpurityBound.Thermo.HeatCapacity.UniformLimit

/-!
# The scale-free core of Sec. S5 ("Vanishing of the boundary heat capacity")

Sec. S5 of the paper *Bulk Entanglement Bounds Quantum Impurity Entropy from Below* fixes a
reference inverse temperature `β₀`, rescales `β = β₀ w`, and works with

* `J(w) = 2 log z_B(β₀ w)` (here: an arbitrary function `f`),
* `J_m(w) = log Z(mβ₀, β₀ w) - π c m / (6 w)` for integers `m ≥ 4`, Eq. (S5)
  (here: `Jm G c m w = G m w - π c m / (6 w)` for an arbitrary family `G m`).

This file proves the estimates of Sec. S5 in this rescaled form, from three properties of the
family `G m` (collected in the structure `ImpurityBound.HeatCapacity.Hyp`):

* `smooth`: every `G m` is smooth on `(0, ∞)`;
* `third`: the third-cumulant bound
  `|G_m'''(w)| ≤ (48/δ³) (e^{G_m(w-δ)} + e^{G_m(w+δ)}) / e^{G_m(w)}`
  (satisfied by `G_m(w) = log Z(mβ₀, β₀ w)` by module M04: the display
  `⟨e^{|β₀H|/m}⟩ ≤ [Z(L, β₀(w - 1/m)) + Z(L, β₀(w + 1/m))] / Z(L, β₀ w)` of Sec. S5);
* `approx`: Eq. (19) on `1/2 ≤ w ≤ 3/2`,
  `0 ≤ J_m(w) - J(w) ≤ K e^{-2π (m/w - 1) Δ₁}`.

The steps of Sec. S5 and the corresponding statements:

* "Equation (19) gives `J_m(w) = J(w) + O(e^{-δm})` on this interval for some `δ > 0`, uniformly in
  `β₀`": `Hyp.approx_bound`, with `δ = 4πΔ₁/3`, `e^{-δ m} = rate gap ^ (3 m)` and the constant
  `approxConst K gap = K e^{2πΔ₁}`.
* "For `3/4 ≤ w ≤ 5/4`, changing `w` by `±1/m` changes `πcm/(6w)` by `O(1)`, and `J_m` is uniformly
  bounded for large `β₀`.  The shifted traces thus bound the energy fluctuations [...] `= O(1)`":
  `Hyp.G_sub_le`.
* "so `J_m''' = O(m³)`": `Hyp.abs_iteratedDeriv_three_Jm_le`, with the explicit constant
  `thirdConst c K S`, where `S` bounds the oscillation of `J` on `[1/2, 3/2]`.
* "For `w` near one, take `h = e^{-δm/3}` and `v = J_{m+1} - J_m`.  The resulting bound on
  `|J_{m+1}'' - J_m''|` is `O(m³ e^{-δm/3})`": `Hyp.abs_iteratedDeriv_two_Jm_succ_sub_le`, with the
  explicit summable majorant `incr c K gap S m` (we take `h = e^{-δm/3}/8` so that the step stays
  inside `[3/4, 5/4]` for all `m`).
* "Since `J_m → J`, [...] identifies the uniform limit of `J_m''` with `J''`.  Summing the tail
  gives `|J'' - J_m''| = O(m³ e^{-δm/3})`": `Hyp.contDiffOn_and_tail`.
* "Now use the same centered difference for `v = J_m - 2 s_B(0)`.  [...] With the same step `h`, the
  two estimates give `limsup |J''(1)| ≤ C m³ e^{-δm/3}`": `Hyp.abs_iteratedDeriv_two_Jm_one_le` and
  the final estimate `Hyp.abs_iteratedDeriv_two_le`:
  `|J''(1)| ≤ 256 s e^{2δm/3} + tailBound m`, where `s = sup_{[1/2,3/2]} |J - c₀|` (which tends to
  zero as `β₀ → ∞` for `c₀ = 2 s_B(0)`) and `tailBound m → 0` as `m → ∞`
  (`tendsto_tailBound`), uniformly in `β₀`.
-/

open Set Filter Topology
open scoped ContDiff

namespace ImpurityBound

namespace HeatCapacity

/-- `J_m(w) = G_m(w) - π c m / (6 w)`: Eq. (S5) of the paper, with `G_m(w) = log Z(mβ₀, β₀ w)`. -/
noncomputable def Jm (G : ℕ → ℝ → ℝ) (c : ℝ) (m : ℕ) (w : ℝ) : ℝ :=
  G m w - Real.pi * c * m / (6 * w)

/-- The decay rate `ρ = e^{-δ/3}` of Sec. S5, with `δ = 4πΔ₁/3` (`Δ₁ = gap`). -/
noncomputable def rate (gap : ℝ) : ℝ := Real.exp (-(4 * Real.pi * gap / 9))

/-- The constant in `J_m = J + O(e^{-δm})`: `0 ≤ J_m - J ≤ approxConst K gap * e^{-δm}`. -/
noncomputable def approxConst (K gap : ℝ) : ℝ := K * Real.exp (2 * Real.pi * gap)

/-- The constant in `J_m''' = O(m³)`: `|J_m'''| ≤ thirdConst c K S * m³` on `[3/4, 5/4]`, where
`S` bounds the oscillation of `J` on `[1/2, 3/2]`. -/
noncomputable def thirdConst (c K S : ℝ) : ℝ :=
  96 * Real.exp (S + K + 4 * Real.pi * |c| / 9) + 256 / 81 * Real.pi * |c|

/-- The summable majorant `O(m³ e^{-δm/3})` of `|J_{m+1}'' - J_m''|` on `[7/8, 9/8]`. -/
noncomputable def incr (c K gap S : ℝ) (m : ℕ) : ℝ :=
  (256 * approxConst K gap + thirdConst c K S / 12 * ((m : ℝ) + 1) ^ 3) * rate gap ^ m

/-- The bound `C m³ e^{-δm/3}` of Sec. S5 for `limsup_{β₀ → ∞} |J''(1)|` (increment plus tail). -/
noncomputable def tailBound (c K gap S : ℝ) (m : ℕ) : ℝ :=
  incr c K gap S m + ∑' k, incr c K gap S (m + k)

/-- The hypotheses of the scale-free core of Sec. S5 on the family `G m` (in the paper
`G m w = log Z(mβ₀, β₀ w)`) and the function `f` (in the paper `f w = J(w) = 2 log z_B(β₀ w)`). -/
structure Hyp (G : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (c K gap : ℝ) : Prop where
  /-- The bulk gap is positive. -/
  gap_pos : 0 < gap
  /-- `log Z` is smooth. -/
  smooth : ∀ m : ℕ, 4 ≤ m → ContDiffOn ℝ ∞ (G m) (Ioi 0)
  /-- The third-cumulant bound of `log Z` (module M04). -/
  third : ∀ m : ℕ, 4 ≤ m → ∀ w δ : ℝ, 0 < δ → δ < w →
    |iteratedDeriv 3 (G m) w| ≤
      48 / δ ^ 3 * (Real.exp (G m (w - δ)) + Real.exp (G m (w + δ))) / Real.exp (G m w)
  /-- Eq. (19) in logarithmic form on `1/2 ≤ w ≤ 3/2`. -/
  approx : ∀ m : ℕ, 4 ≤ m → ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2),
    0 ≤ G m w - Real.pi * c * m / (6 * w) - f w ∧
    G m w - Real.pi * c * m / (6 * w) - f w ≤
      K * Real.exp (-(2 * Real.pi * (m / w - 1) * gap))

/-! ### Elementary facts about the constants -/

theorem rate_pos (gap : ℝ) : 0 < rate gap := Real.exp_pos _

theorem rate_lt_one {gap : ℝ} (hgap : 0 < gap) : rate gap < 1 := by
  unfold rate
  rw [Real.exp_lt_one_iff]
  have := Real.pi_pos
  have : 0 < 4 * Real.pi * gap / 9 := by positivity
  linarith

theorem rate_pow_le_one {gap : ℝ} (hgap : 0 < gap) (n : ℕ) : rate gap ^ n ≤ 1 :=
  pow_le_one₀ (rate_pos gap).le (rate_lt_one hgap).le

theorem thirdConst_nonneg (c K S : ℝ) : 0 ≤ thirdConst c K S := by
  unfold thirdConst
  have := Real.pi_pos
  positivity

/-- The third derivative of `w ↦ a / (6 w)` is `-a / w⁴`. -/
theorem iteratedDeriv_three_div_six_mul (a w : ℝ) :
    iteratedDeriv 3 (fun w : ℝ => a / (6 * w)) w = -(a / w ^ 4) := by
  have e : (fun w : ℝ => a / (6 * w)) = fun w => (a / 6) * w⁻¹ := by
    funext w
    ring
  have h3 : iteratedDeriv 3 (fun w : ℝ => w⁻¹) w = -6 * (w ^ 4)⁻¹ := by
    rw [iteratedDeriv_eq_iterate]
    have := iter_deriv_inv 3 w
    have e2 : (fun w : ℝ => w⁻¹) = Inv.inv := rfl
    rw [e2, this]
    have e3 : (-1 - ((3 : ℕ) : ℤ)) = -4 := by norm_num
    rw [e3, zpow_neg]
    norm_num [Nat.factorial]
  rw [e, iteratedDeriv_const_mul_field, h3]
  ring

namespace Hyp

variable {G : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {c K gap : ℝ}

/-- The prefactor `K` of Eq. (19) is nonnegative. -/
theorem K_nonneg (h : Hyp G f c K gap) : 0 ≤ K := by
  obtain ⟨h1, h2⟩ := h.approx 4 le_rfl 1 ⟨by norm_num, by norm_num⟩
  exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 (h1.trans h2)

theorem approxConst_nonneg (h : Hyp G f c K gap) : 0 ≤ approxConst K gap :=
  mul_nonneg h.K_nonneg (Real.exp_pos _).le

/-- "Equation (19) gives `J_m(w) = J(w) + O(e^{-δm})` on this interval for some `δ > 0`":
`0 ≤ J_m(w) - J(w) ≤ K e^{2πΔ₁} e^{-δm}` with `e^{-δm} = rate gap ^ (3m)`, and also
`J_m(w) - J(w) ≤ K`, for `1/2 ≤ w ≤ 3/2` and `m ≥ 4`. -/
theorem approx_bound (h : Hyp G f c K gap) {m : ℕ} (hm : 4 ≤ m) {w : ℝ}
    (hw : w ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    0 ≤ Jm G c m w - f w ∧ Jm G c m w - f w ≤ approxConst K gap * rate gap ^ (3 * m) ∧
      Jm G c m w - f w ≤ K := by
  obtain ⟨h1, h2⟩ := h.approx m hm w hw
  have hK := h.K_nonneg
  have hgap := h.gap_pos
  have hpi := Real.pi_pos
  have hw0 : 0 < w := by linarith [hw.1]
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hmw : (2 : ℝ) / 3 * m ≤ m / w := by
    rw [le_div_iff₀ hw0]
    nlinarith [hw.2]
  have hmw1 : (1 : ℝ) ≤ m / w := by
    rw [le_div_iff₀ hw0]
    linarith [hw.2]
  have hpg : 0 < Real.pi * gap := mul_pos hpi hgap
  refine ⟨h1, h2.trans ?_, h2.trans ?_⟩
  · unfold approxConst rate
    rw [← Real.exp_nat_mul, mul_assoc K, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
    push_cast
    nlinarith
  · have : Real.exp (-(2 * Real.pi * (m / w - 1) * gap)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    nlinarith

/-- `J_m` is smooth on `(0, ∞)`. -/
theorem contDiffOn_Jm (h : Hyp G f c K gap) {m : ℕ} (hm : 4 ≤ m) :
    ContDiffOn ℝ ∞ (Jm G c m) (Ioi 0) := by
  unfold Jm
  refine (h.smooth m hm).sub (contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id) ?_)
  intro x hx
  have : (0 : ℝ) < x := hx
  show (6 : ℝ) * x ≠ 0
  positivity

theorem contDiffAt_Jm (h : Hyp G f c K gap) {m : ℕ} (hm : 4 ≤ m) {w : ℝ} (hw : 0 < w) :
    ContDiffAt ℝ ∞ (Jm G c m) w :=
  (h.contDiffOn_Jm hm).contDiffAt (Ioi_mem_nhds hw)

/-- The third derivative of `J_m`: `J_m'''(w) = G_m'''(w) + π c m / w⁴`. -/
theorem iteratedDeriv_three_Jm (h : Hyp G f c K gap) {m : ℕ} (hm : 4 ≤ m) {w : ℝ} (hw : 0 < w) :
    iteratedDeriv 3 (Jm G c m) w = iteratedDeriv 3 (G m) w + Real.pi * c * m / w ^ 4 := by
  have hG : ContDiffAt ℝ 3 (G m) w :=
    ((h.smooth m hm).contDiffAt (Ioi_mem_nhds hw)).of_le
      (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  have hq : ContDiffAt ℝ 3 (fun w : ℝ => Real.pi * c * m / (6 * w)) w := by
    refine contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) ?_
    show (6 : ℝ) * w ≠ 0
    positivity
  have e : Jm G c m = G m - fun w : ℝ => Real.pi * c * m / (6 * w) := rfl
  rw [e, iteratedDeriv_sub hG hq, iteratedDeriv_three_div_six_mul]
  ring

end Hyp

end HeatCapacity

end ImpurityBound

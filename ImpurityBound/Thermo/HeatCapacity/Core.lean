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

/-- The decay rate is positive. -/
theorem rate_pos (gap : ℝ) : 0 < rate gap := Real.exp_pos _

/-- The decay rate is `< 1` for a positive gap. -/
theorem rate_lt_one {gap : ℝ} (hgap : 0 < gap) : rate gap < 1 := by
  unfold rate
  rw [Real.exp_lt_one_iff]
  have := Real.pi_pos
  have : 0 < 4 * Real.pi * gap / 9 := by positivity
  linarith

/-- Powers of the decay rate are `≤ 1`. -/
theorem rate_pow_le_one {gap : ℝ} (hgap : 0 < gap) (n : ℕ) : rate gap ^ n ≤ 1 :=
  pow_le_one₀ (rate_pos gap).le (rate_lt_one hgap).le

/-- The constant in `J_m''' = O(m³)` is nonnegative. -/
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

/-- The majorant `incr` is summable (`∑ m³ ρ^m < ∞` for `0 < ρ < 1`). -/
theorem summable_incr (c K S : ℝ) {gap : ℝ} (hgap : 0 < gap) : Summable (incr c K gap S) := by
  have hr : ‖rate gap‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (rate_pos gap)]
    exact rate_lt_one hgap
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h3 := summable_pow_mul_geometric_of_norm_lt_one 3 hr
  have h := (h0.mul_left (256 * approxConst K gap)).add
    ((h3.add ((h2.mul_left 3).add ((h1.mul_left 3).add h0))).mul_left (thirdConst c K S / 12))
  refine h.congr fun m => ?_
  unfold incr
  ring

/-- `tailBound m → 0` as `m → ∞` ("Taking `m → ∞` proves `J''(1) → 0`"). -/
theorem tendsto_tailBound (c K S : ℝ) {gap : ℝ} (hgap : 0 < gap) :
    Tendsto (tailBound c K gap S) atTop (𝓝 0) := by
  have hs := summable_incr c K S hgap
  have h1 := hs.tendsto_atTop_zero
  have h2 := tendsto_sum_nat_add (incr c K gap S)
  have h := h1.add h2
  simp only [add_zero] at h
  refine h.congr fun m => ?_
  unfold tailBound
  congr 1
  exact tsum_congr fun k => by rw [add_comm]

namespace Hyp

variable {G : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {c K gap : ℝ}

/-- The prefactor `K` of Eq. (19) is nonnegative. -/
theorem K_nonneg (h : Hyp G f c K gap) : 0 ≤ K := by
  obtain ⟨h1, h2⟩ := h.approx 4 le_rfl 1 ⟨by norm_num, by norm_num⟩
  exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 (h1.trans h2)

/-- The constant in `J_m = J + O(e^{-δm})` is nonnegative. -/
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

/-- `J_m` is smooth at every `w > 0`. -/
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

/-- "For `3/4 ≤ w ≤ 5/4`, changing `w` by `±1/m` changes `πcm/(6w)` by `O(1)`, and `J_m` is
uniformly bounded": if `S` bounds the oscillation of `J` on `[1/2, 3/2]`, then
`log Z(mβ₀, β₀ w') - log Z(mβ₀, β₀ w) ≤ S + K + 4π|c|/9` for `|w' - w| ≤ 1/m`.  Exponentiating,
this is the `O(1)` bound on the ratio of shifted traces displayed in Sec. S5. -/
theorem G_sub_le (h : Hyp G f c K gap) {S : ℝ}
    (hS : ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ w' ∈ Icc (1 / 2 : ℝ) (3 / 2), f w' - f w ≤ S)
    {m : ℕ} (hm : 4 ≤ m) {w w' : ℝ} (hw : w ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (hw' : w' ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hd : |w' - w| ≤ 1 / m) :
    G m w' - G m w ≤ S + K + 4 * Real.pi * |c| / 9 := by
  have hw₀ : w ∈ Icc (1 / 2 : ℝ) (3 / 2) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨-, -, a3⟩ := h.approx_bound hm hw'
  obtain ⟨b1, -, -⟩ := h.approx_bound hm hw₀
  have hf := hS w hw₀ w' hw'
  have hpi := Real.pi_pos
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hw0 : 0 < w := by linarith [hw.1]
  have hw'0 : 0 < w' := by linarith [hw'.1]
  have hww : (3 : ℝ) / 8 ≤ w * w' := by nlinarith [hw.1, hw'.1]
  have key : |Real.pi * c * m / (6 * w') - Real.pi * c * m / (6 * w)| ≤
      4 * Real.pi * |c| / 9 := by
    have e : Real.pi * c * m / (6 * w') - Real.pi * c * m / (6 * w)
        = Real.pi * c * (m * (w - w')) / (6 * (w * w')) := by
      field_simp
    have hmd : |(m : ℝ) * (w - w')| ≤ 1 := by
      rw [abs_mul, abs_of_pos hm0, abs_sub_comm]
      calc (m : ℝ) * |w' - w| ≤ m * (1 / m) := by gcongr
        _ = 1 := by field_simp
    have h6 : (0 : ℝ) < 6 * (w * w') := by positivity
    rw [e, abs_div, abs_mul, abs_mul, abs_of_pos hpi, abs_of_pos h6,
      div_le_div_iff₀ h6 (by norm_num)]
    have hc := abs_nonneg c
    have h1 : Real.pi * |c| * |(m : ℝ) * (w - w')| ≤ Real.pi * |c| * 1 := by gcongr
    nlinarith [mul_nonneg (mul_nonneg hpi.le hc) (sub_nonneg.2 hww)]
  unfold Jm at a3 b1
  have := (abs_le.1 key).2
  linarith

/-- "It follows that `⟨|β₀H|³⟩ = O(m³)`.  The third derivative of `log Z` with respect to `w` is
minus the third centered moment of `β₀H`, so `J_m''' = O(m³)`":
`|J_m'''(w)| ≤ thirdConst c K S * m³` for `3/4 ≤ w ≤ 5/4`, `m ≥ 4`. -/
theorem abs_iteratedDeriv_three_Jm_le (h : Hyp G f c K gap) {S : ℝ}
    (hS : ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ w' ∈ Icc (1 / 2 : ℝ) (3 / 2), f w' - f w ≤ S)
    {m : ℕ} (hm : 4 ≤ m) {w : ℝ} (hw : w ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
    |iteratedDeriv 3 (Jm G c m) w| ≤ thirdConst c K S * (m : ℝ) ^ 3 := by
  have hpi := Real.pi_pos
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hw0 : 0 < w := by linarith [hw.1]
  have hδ : (0 : ℝ) < 1 / m := by positivity
  have hδ4 : (1 : ℝ) / m ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hm0 (by norm_num)]
    linarith
  have hδw : (1 : ℝ) / m < w := by linarith [hw.1]
  have h3 := h.third m hm w (1 / m) hδ hδw
  have hminus : G m (w - 1 / m) - G m w ≤ S + K + 4 * Real.pi * |c| / 9 :=
    h.G_sub_le hS hm hw ⟨by linarith [hw.1], by linarith [hw.2]⟩
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ])
  have hplus : G m (w + 1 / m) - G m w ≤ S + K + 4 * Real.pi * |c| / 9 :=
    h.G_sub_le hS hm hw ⟨by linarith [hw.1], by linarith [hw.2]⟩
      (by rw [add_sub_cancel_left, abs_of_pos hδ])
  have hratio : (Real.exp (G m (w - 1 / m)) + Real.exp (G m (w + 1 / m))) / Real.exp (G m w)
      ≤ 2 * Real.exp (S + K + 4 * Real.pi * |c| / 9) := by
    rw [add_div, ← Real.exp_sub, ← Real.exp_sub]
    have e1 := Real.exp_le_exp.2 hminus
    have e2 := Real.exp_le_exp.2 hplus
    linarith
  have hG3 : |iteratedDeriv 3 (G m) w| ≤
      96 * Real.exp (S + K + 4 * Real.pi * |c| / 9) * (m : ℝ) ^ 3 := by
    calc |iteratedDeriv 3 (G m) w|
        ≤ 48 / (1 / (m : ℝ)) ^ 3 * (Real.exp (G m (w - 1 / m)) + Real.exp (G m (w + 1 / m))) /
            Real.exp (G m w) := h3
      _ = 48 * (m : ℝ) ^ 3 * ((Real.exp (G m (w - 1 / m)) + Real.exp (G m (w + 1 / m))) /
            Real.exp (G m w)) := by
          field_simp
      _ ≤ 48 * (m : ℝ) ^ 3 * (2 * Real.exp (S + K + 4 * Real.pi * |c| / 9)) := by gcongr
      _ = 96 * Real.exp (S + K + 4 * Real.pi * |c| / 9) * (m : ℝ) ^ 3 := by ring
  have hq : |Real.pi * c * m / w ^ 4| ≤ 256 / 81 * Real.pi * |c| * (m : ℝ) ^ 3 := by
    have hw4 : (81 : ℝ) / 256 ≤ w ^ 4 := by
      have h0 : (3 / 4 : ℝ) ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ (by norm_num) hw.1 4
      norm_num at h0
      linarith
    have hm3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h1 : (81 : ℝ) / 256 * m ≤ (m : ℝ) ^ 3 * w ^ 4 := by
      calc (81 : ℝ) / 256 * m ≤ w ^ 4 * (m : ℝ) ^ 3 := by gcongr
        _ = (m : ℝ) ^ 3 * w ^ 4 := by ring
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hpi, abs_of_pos hm0, abs_of_pos (pow_pos hw0 4),
      div_le_iff₀ (pow_pos hw0 4)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hpi.le (abs_nonneg c))]
  rw [h.iteratedDeriv_three_Jm hm hw0]
  calc |iteratedDeriv 3 (G m) w + Real.pi * c * m / w ^ 4|
      ≤ |iteratedDeriv 3 (G m) w| + |Real.pi * c * m / w ^ 4| := abs_add_le _ _
    _ ≤ thirdConst c K S * (m : ℝ) ^ 3 := by
        unfold thirdConst
        linarith

/-- "For `w` near one, take `h = e^{-δm/3}` and `v = J_{m+1} - J_m`.  The resulting bound on
`|J_{m+1}'' - J_m''|` is `O(m³ e^{-δm/3})`": for `7/8 ≤ w ≤ 9/8` and `m ≥ 4`,
`|J_{m+1}''(w) - J_m''(w)| ≤ incr c K gap S m`
(centered difference of step `h = e^{-δm/3}/8`). -/
theorem abs_iteratedDeriv_two_Jm_succ_sub_le (h : Hyp G f c K gap) {S : ℝ}
    (hS : ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ w' ∈ Icc (1 / 2 : ℝ) (3 / 2), f w' - f w ≤ S)
    {m : ℕ} (hm : 4 ≤ m) {w : ℝ} (hw : w ∈ Icc (7 / 8 : ℝ) (9 / 8)) :
    |iteratedDeriv 2 (Jm G c (m + 1)) w - iteratedDeriv 2 (Jm G c m) w| ≤ incr c K gap S m := by
  obtain ⟨r, hr⟩ : ∃ r, r = rate gap ^ m := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ pow_pos (rate_pos gap) m
  have hr1 : r ≤ 1 := hr ▸ rate_pow_le_one h.gap_pos m
  have hh : 0 < r / 8 := by positivity
  have hsub1 : Icc (w - r / 8) (w + r / 8) ⊆ Icc (3 / 4 : ℝ) (5 / 4) := fun t ht =>
    ⟨by linarith [ht.1, hw.1], by linarith [ht.2, hw.2]⟩
  have hsubI : Icc (3 / 4 : ℝ) (5 / 4) ⊆ Icc (1 / 2 : ℝ) (3 / 2) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub0 : Icc (w - r / 8) (w + r / 8) ⊆ Ioi (0 : ℝ) := fun t ht => by
    have := (hsub1 ht).1
    show (0 : ℝ) < t
    linarith
  have hm1 : 4 ≤ m + 1 := by omega
  have hcd : ∀ k, 4 ≤ k → ContDiffOn ℝ 3 (Jm G c k) (Icc (w - r / 8) (w + r / 8)) :=
    fun k hk => ((h.contDiffOn_Jm hk).of_le
      (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))).mono hsub0
  have hB := thirdConst_nonneg c K S
  have hK' := h.approxConst_nonneg
  have e3 : rate gap ^ (3 * m) = r ^ 3 := by rw [hr, ← pow_mul, mul_comm]
  have hmm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm3 : (m : ℝ) ^ 3 ≤ ((m : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hmm (by linarith) 3
  refine (centered_difference_bound_sub hh (hcd (m + 1) hm1) (hcd m hm)
    (A := approxConst K gap * r ^ 3)
    (B := thirdConst c K S * ((m : ℝ) + 1) ^ 3 + thirdConst c K S * (m : ℝ) ^ 3) ?_ ?_).trans ?_
  · intro t ht
    obtain ⟨a1, a2, -⟩ := h.approx_bound hm1 (hsubI (hsub1 ht))
    obtain ⟨b1, b2, -⟩ := h.approx_bound hm (hsubI (hsub1 ht))
    have hle : rate gap ^ (3 * (m + 1)) ≤ rate gap ^ (3 * m) :=
      pow_le_pow_of_le_one (rate_pos gap).le (rate_lt_one h.gap_pos).le (by omega)
    have a2' : Jm G c (m + 1) t - f t ≤ approxConst K gap * r ^ 3 := by
      rw [← e3]
      exact a2.trans (mul_le_mul_of_nonneg_left hle hK')
    rw [e3] at b2
    rw [abs_le]
    constructor <;> linarith
  · intro t ht
    have t3 := hsub1 (Ioo_subset_Icc_self ht)
    have u1 := h.abs_iteratedDeriv_three_Jm_le hS hm1 t3
    have u2 := h.abs_iteratedDeriv_three_Jm_le hS hm t3
    push_cast at u1
    exact (abs_sub _ _).trans (add_le_add u1 u2)
  · have e1 : 4 * (approxConst K gap * r ^ 3) / (r / 8) ^ 2 = 256 * approxConst K gap * r := by
      field_simp
      ring
    unfold incr
    rw [e1, ← hr]
    nlinarith [mul_nonneg (mul_nonneg hr0.le hB) (sub_nonneg.2 hm3)]

/-- "Now use the same centered difference for `v = J_m - 2 s_B(0)`.  At fixed `m`, its supremum
near `w = 1` is at most `O(e^{-δm}) + o(1)`": if `|J - c₀| ≤ s` on `[1/2, 3/2]`, then
`|J_m''(1)| ≤ 256 s e^{2δm/3} + incr c K gap S m` (same step `h = e^{-δm/3}/8`). -/
theorem abs_iteratedDeriv_two_Jm_one_le (h : Hyp G f c K gap) {S : ℝ}
    (hS : ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ w' ∈ Icc (1 / 2 : ℝ) (3 / 2), f w' - f w ≤ S)
    {c₀ s : ℝ} (hs : ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), |f w - c₀| ≤ s) {m : ℕ} (hm : 4 ≤ m) :
    |iteratedDeriv 2 (Jm G c m) 1| ≤ 256 * s / rate gap ^ (2 * m) + incr c K gap S m := by
  obtain ⟨r, hr⟩ : ∃ r, r = rate gap ^ m := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ pow_pos (rate_pos gap) m
  have hr1 : r ≤ 1 := hr ▸ rate_pow_le_one h.gap_pos m
  have hh : 0 < r / 8 := by positivity
  have hsub1 : Icc ((1 : ℝ) - r / 8) (1 + r / 8) ⊆ Icc (3 / 4 : ℝ) (5 / 4) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsubI : Icc (3 / 4 : ℝ) (5 / 4) ⊆ Icc (1 / 2 : ℝ) (3 / 2) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub0 : Icc ((1 : ℝ) - r / 8) (1 + r / 8) ⊆ Ioi (0 : ℝ) := fun t ht => by
    have := (hsub1 ht).1
    show (0 : ℝ) < t
    linarith
  have hcd : ContDiffOn ℝ 3 (Jm G c m) (Icc ((1 : ℝ) - r / 8) (1 + r / 8)) :=
    ((h.contDiffOn_Jm hm).of_le (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))).mono hsub0
  have hB := thirdConst_nonneg c K S
  have hK' := h.approxConst_nonneg
  have e3 : rate gap ^ (3 * m) = r ^ 3 := by rw [hr, ← pow_mul, mul_comm]
  have e2 : rate gap ^ (2 * m) = r ^ 2 := by rw [hr, ← pow_mul, mul_comm]
  have hmm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm3 : (m : ℝ) ^ 3 ≤ ((m : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hmm (by linarith) 3
  refine (centered_difference_bound_sub_const c₀ hh hcd
    (A := s + approxConst K gap * r ^ 3) (B := thirdConst c K S * (m : ℝ) ^ 3) ?_ ?_).trans ?_
  · intro t ht
    obtain ⟨b1, b2, -⟩ := h.approx_bound hm (hsubI (hsub1 ht))
    have hs' := abs_le.1 (hs t (hsubI (hsub1 ht)))
    rw [e3] at b2
    rw [abs_le]
    constructor <;> linarith
  · intro t ht
    exact h.abs_iteratedDeriv_three_Jm_le hS hm (hsub1 (Ioo_subset_Icc_self ht))
  · have e1 : 4 * (s + approxConst K gap * r ^ 3) / (r / 8) ^ 2
        = 256 * s / r ^ 2 + 256 * approxConst K gap * r := by
      field_simp
      ring
    unfold incr
    rw [e1, e2, ← hr]
    have hm0 : 0 ≤ (m : ℝ) ^ 3 := by positivity
    nlinarith [mul_nonneg (mul_nonneg hr0.le hB) (sub_nonneg.2 hm3),
      mul_nonneg (mul_nonneg hr0.le hB) hm0]

/-- "Since `J_m → J`, [...] identifies the uniform limit of `J_m''` with `J''`.  Summing the tail
gives `|J'' - J_m''| = O(m³ e^{-δm/3})`": `J` is `C²` on `(7/8, 9/8)` and
`|J''(x) - J_m''(x)| ≤ ∑_{k ≥ m} incr c K gap S k` there, for every `m ≥ 4`. -/
theorem contDiffOn_and_tail (h : Hyp G f c K gap) {S : ℝ}
    (hS : ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ w' ∈ Icc (1 / 2 : ℝ) (3 / 2), f w' - f w ≤ S) :
    ContDiffOn ℝ 2 f (Ioo (7 / 8) (9 / 8)) ∧
      ∀ x ∈ Ioo (7 / 8 : ℝ) (9 / 8), ∀ m : ℕ, 4 ≤ m →
        |iteratedDeriv 2 f x - iteratedDeriv 2 (Jm G c m) x| ≤
          ∑' k, incr c K gap S (m + k) := by
  have hsubI : Ioo (7 / 8 : ℝ) (9 / 8) ⊆ Icc (1 / 2 : ℝ) (3 / 2) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub0 : Ioo (7 / 8 : ℝ) (9 / 8) ⊆ Ioi (0 : ℝ) := fun t ht => by
    show (0 : ℝ) < t
    linarith [ht.1]
  have key := contDiffOn_two_of_summable_increments (F := fun n => Jm G c (n + 4)) (f := f)
    (a := 7 / 8) (b := 9 / 8) (A := fun n => approxConst K gap * rate gap ^ (3 * (n + 4)))
    (d := fun n => incr c K gap S (n + 4)) ?_ ?_ ?_ ?_ ?_
  · refine ⟨key.1, fun x hx m hm => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
    refine (key.2 x hx n).trans (le_of_eq (tsum_congr fun k => ?_))
    show incr c K gap S (n + k + 4) = incr c K gap S (n + 4 + k)
    rw [add_right_comm]
  · intro n
    exact ((h.contDiffOn_Jm (by omega)).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).mono hsub0
  · intro n x hx
    obtain ⟨a1, a2, -⟩ := h.approx_bound (m := n + 4) (by omega) (hsubI hx)
    rw [abs_of_nonneg a1]
    exact a2
  · have h0 : Tendsto (fun n : ℕ => rate gap ^ (3 * (n + 4))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (rate_pos gap).le (rate_lt_one h.gap_pos)).comp
        (tendsto_atTop_mono (fun n => show id n ≤ 3 * (n + 4) by simp only [id]; omega)
          tendsto_id)
    simpa using h0.const_mul (approxConst K gap)
  · intro n x hx
    exact h.abs_iteratedDeriv_two_Jm_succ_sub_le hS (m := n + 4) (by omega) ⟨hx.1.le, hx.2.le⟩
  · exact (summable_nat_add_iff 4).2 (summable_incr c K S h.gap_pos)

/-- **The final estimate of Sec. S5** ("With the same step `h`, the two estimates give
`limsup_{β₀ → ∞} |J''(1)| ≤ C m³ e^{-δm/3}`"): if `S` bounds the oscillation of `J` on
`[1/2, 3/2]` and `|J - c₀| ≤ s` there, then for every `m ≥ 4`
`|J''(1)| ≤ 256 s e^{2δm/3} + tailBound c K gap S m`. -/
theorem abs_iteratedDeriv_two_le (h : Hyp G f c K gap) {S : ℝ}
    (hS : ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ w' ∈ Icc (1 / 2 : ℝ) (3 / 2), f w' - f w ≤ S)
    {c₀ s : ℝ} (hs : ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), |f w - c₀| ≤ s) {m : ℕ} (hm : 4 ≤ m) :
    |iteratedDeriv 2 f 1| ≤ 256 * s / rate gap ^ (2 * m) + tailBound c K gap S m := by
  have h1 := (h.contDiffOn_and_tail hS).2 1 ⟨by norm_num, by norm_num⟩ m hm
  have h2 := h.abs_iteratedDeriv_two_Jm_one_le hS hs hm
  have h3 : |iteratedDeriv 2 f 1| ≤
      |iteratedDeriv 2 f 1 - iteratedDeriv 2 (Jm G c m) 1| + |iteratedDeriv 2 (Jm G c m) 1| := by
    have := abs_add_le (iteratedDeriv 2 f 1 - iteratedDeriv 2 (Jm G c m) 1)
      (iteratedDeriv 2 (Jm G c m) 1)
    simpa using this
  unfold tailBound
  linarith

/-- `J` is bounded on `[1/2, 3/2]` (it is squeezed between `J_4 - K` and `J_4`), so its
oscillation there is bounded. -/
theorem exists_osc (h : Hyp G f c K gap) :
    ∃ S, ∀ w ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ w' ∈ Icc (1 / 2 : ℝ) (3 / 2), f w' - f w ≤ S := by
  have hc : ContinuousOn (Jm G c 4) (Icc (1 / 2 : ℝ) (3 / 2)) :=
    (h.contDiffOn_Jm le_rfl).continuousOn.mono fun t ht => by
      show (0 : ℝ) < t
      linarith [ht.1]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨2 * C + K, fun w hw w' hw' => ?_⟩
  obtain ⟨a1, -, -⟩ := h.approx_bound le_rfl hw'
  obtain ⟨-, -, b3⟩ := h.approx_bound le_rfl hw
  have c1 := abs_le.1 (hC w' hw')
  have c2 := abs_le.1 (hC w hw)
  linarith [c1.2, c2.1]

/-- **`J` is twice continuously differentiable** near `w = 1` (Sec. S5). -/
theorem contDiffOn (h : Hyp G f c K gap) : ContDiffOn ℝ 2 f (Ioo (7 / 8) (9 / 8)) := by
  obtain ⟨S, hS⟩ := h.exists_osc
  exact (h.contDiffOn_and_tail hS).1

end Hyp

end HeatCapacity

end ImpurityBound

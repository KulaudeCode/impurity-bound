import Mathlib

/-!
# Numerical constants of the replica geometry at the symmetric cross ratio

This file formalizes the numerical part of Sec. S4 ("The replica geometry at the symmetric cross
ratio") of the paper *Bulk Entanglement Bounds Quantum Impurity Entropy from Below*, i.e. the
text from "Every pair of circles has the same inversive distance `C`" up to and including
Eq. (S4):

* the displayed chain `C = 3/(2 s_*²) - 1 = (2d² - a²)/a² = (1 - d² + a²)/(2a)` with
  `s_* = sin(π/12)` and the sentence "Thus `C = 11 + 6√3`, `a = [C + √((C+1)(C-1/2))]⁻¹` and
  `d = a √((C+1)/2)`": `Cinv`, `aStar`, `dStar`, `Cinv_eq_sin`, `inversive_inner`,
  `inversive_outer`, `inversive_chain`;
* "rescale the remaining outer circle to unit radius.  The inner disk now has centre of modulus
  `qd` and radius `qa`, where `q = e^{π/3}` and `q(d+a) < 1`": `qStar`, `log_qStar`,
  `qStar_mul_lt_one`;
* Eq. (S3), `cosh ℓ = (1 - q²d² + q²a²)/(2qa)` and `λ sinh ℓ = (1 + q²d² - q²a²)/(2qa)`, taken
  as the *definitions* of `ℓ > 0` and `λ`: `coshEll`, `ellStar`, `lamStar`, `cosh_ellStar`,
  `ellStar_pos`, `lamStar_mul_sinh` (the two equations determine `ℓ ≥ 0` and `λ` uniquely:
  `eq_ellStar_of_cosh`, `eq_lamStar_of_mul_sinh`);
* "Subtracting the squares of the two expressions gives `λ² = 1 + (C+1)/(2 sinh² ℓ)`":
  `lamStar_sq`;
* "With the values of `d` and `a` above, `7.20 < cosh ℓ < 7.22`.  Hence `ℓ < 8/3` and
  `λ < 10/9`": `coshEll_gt`, `coshEll_lt`, `ellStar_lt`, `lamStar_lt` (and `one_le_lamStar`);
* Eq. (S4), `35π/288 + 5λℓ/24 < 55/144 + 50/81 = 1295/1296 < 1` ("where we used `π < 22/7`"):
  `coefficient_pi_term_lt`, `coefficient_lam_term_lt`, `coefficient_rhs_eq`, `coefficient_lt`,
  `coefficient_lt_one`;
* the integral of the pressure weight of Eq. (12), `⟨D⟩_{ψ_u} ≤ (c/12)(1 + 1/(4u²))`, behind
  "`π ∫_{2/3}^1 ⟨D⟩_{ψ_v} dv ≤ 11πc/288` and `⟨D⟩_{ψ₁} ≤ 5c/48`": `integral_pressure_weight`,
  `pressure_weight_one`, and `coefficient_assembly` for the bookkeeping "Including the Casimir
  term `πc/12` from Eq. (10), the coefficient of `c` is therefore at most ...".

All statements are proved unconditionally and nothing is weakened.  The numerical inequalities
are obtained from the rational enclosures
`1.73205 < √3 < 1.73206`, `21.3923 < C < 21.39236`, `0.023244 < a < 0.0232443`, `d < 0.0778`,
`2.8496 < q < 2.8497` (from `Real.pi_gt_d6`, `Real.pi_lt_d6`, `Real.exp_one_gt_d9`,
`Real.exp_one_lt_d9` and Taylor bounds for `exp`), `0.066236 < q a < 0.06624` and
`14.38 < e^{8/3}`, so that `cosh ℓ < 7.22 < cosh (8/3)`.

The geometric meaning of the three expressions for `C` (inversive distances) and of Eq. (S3)
(disk automorphisms) is the subject of `ImpurityBound.Geometry.Mobius` and
`ImpurityBound.Geometry.Caps`; this file does not import them.  `coshEll_eq_disk` and
`lamStar_mul_sinh_disk` restate (S3) in the form used there.
-/

namespace ImpurityBound.Geometry

open Real

noncomputable section

/-! ### The inversive distance `C = 11 + 6√3` -/

/-- The common inversive distance `C = 11 + 6√3` of every pair of the three circles
(Sec. S4, "Thus `C = 11 + 6√3`"). -/
def Cinv : ℝ := 11 + 6 * √3

theorem sqrt_three_gt : (1.73205 : ℝ) < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_three_lt : √3 < (1.73206 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem Cinv_gt : (21.3923 : ℝ) < Cinv := by
  have := sqrt_three_gt
  unfold Cinv; linarith

theorem Cinv_lt : Cinv < (21.39236 : ℝ) := by
  have := sqrt_three_lt
  unfold Cinv; linarith

theorem Cinv_pos : 0 < Cinv := lt_trans (by norm_num) Cinv_gt

/-- `sin²(π/12) = (2 - √3)/4` (the squared common radius `s_*²` of Sec. S4). -/
theorem sin_pi_div_twelve_sq : Real.sin (π / 12) ^ 2 = (2 - √3) / 4 := by
  have h : (2 : ℝ) * (π / 12) = π / 6 := by ring
  rw [Real.sin_sq_eq_half_sub, h, Real.cos_pi_div_six]; ring

/-- First expression for the inversive distance, `C = 3/(2 s_*²) - 1` with
`s_* = sin(π/12)`, evaluated: `C = 11 + 6√3`. -/
theorem Cinv_eq_sin : 3 / (2 * Real.sin (π / 12) ^ 2) - 1 = Cinv := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt := sqrt_three_lt
  have hne : (2 : ℝ) - √3 ≠ 0 := by linarith
  rw [sin_pi_div_twelve_sq, Cinv]
  field_simp
  nlinarith [h3]

/-! ### The radius `a` and the centre distance `d` -/

/-- The radius `a = [C + √((C+1)(C-1/2))]⁻¹` of the two inner disks in the normal form of
Sec. S4. -/
def aStar : ℝ := (Cinv + √((Cinv + 1) * (Cinv - 1 / 2)))⁻¹

/-- The distance `d = a √((C+1)/2)` of the centres of the two inner disks from the origin. -/
def dStar : ℝ := aStar * √((Cinv + 1) / 2)

theorem aStar_pos : 0 < aStar := by
  have hC := Cinv_pos
  have hs := Real.sqrt_nonneg ((Cinv + 1) * (Cinv - 1 / 2))
  unfold aStar
  positivity

/-- `a` is the positive root of `(C-1)/2 · a² + 2 C a = 1`. -/
theorem aStar_quadratic : (Cinv - 1) / 2 * aStar ^ 2 + 2 * Cinv * aStar = 1 := by
  have hC := Cinv_gt
  unfold aStar
  set S := √((Cinv + 1) * (Cinv - 1 / 2)) with hSdef
  have hs : 0 ≤ S := Real.sqrt_nonneg _
  have hS : S ^ 2 = (Cinv + 1) * (Cinv - 1 / 2) := Real.sq_sqrt (by nlinarith)
  have hne : Cinv + S ≠ 0 := by linarith
  field_simp
  linear_combination (-2 : ℝ) * hS

theorem dStar_sq : dStar ^ 2 = aStar ^ 2 * ((Cinv + 1) / 2) := by
  have hC := Cinv_pos
  unfold dStar
  rw [mul_pow, Real.sq_sqrt (by positivity)]

theorem dStar_pos : 0 < dStar := by
  have hC := Cinv_pos
  have := aStar_pos
  unfold dStar
  positivity

theorem aStar_gt : (0.023244 : ℝ) < aStar := by
  have hq := aStar_quadratic
  have hC := Cinv_lt
  have hC' := Cinv_gt
  have ha := aStar_pos
  by_contra! h
  have h1 : aStar ^ 2 ≤ 0.023244 ^ 2 := by nlinarith
  nlinarith

theorem aStar_lt : aStar < (0.0232443 : ℝ) := by
  have hq := aStar_quadratic
  have hC := Cinv_lt
  have hC' := Cinv_gt
  have ha := aStar_pos
  by_contra! h
  have h1 : (0.0232443 : ℝ) ^ 2 ≤ aStar ^ 2 := by nlinarith
  nlinarith

/-- The two inner disks are disjoint from each other (`a < d`). -/
theorem aStar_lt_dStar : aStar < dStar := by
  have ha := aStar_pos
  have hC := Cinv_gt
  have h1 : (1 : ℝ) < √((Cinv + 1) / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  unfold dStar
  nlinarith

theorem dStar_lt : dStar < (0.0778 : ℝ) := by
  have hd := dStar_pos
  have hsq := dStar_sq
  have ha := aStar_pos
  have ha' := aStar_lt
  have hC := Cinv_lt
  have hC' := Cinv_gt
  have h1 : aStar ^ 2 < 0.0232443 ^ 2 := by nlinarith
  by_contra! h
  have h2 : (0.0778 : ℝ) ^ 2 ≤ dStar ^ 2 := by nlinarith
  nlinarith

/-- The inner disks lie inside the unit disk (`d + a < 1`). -/
theorem dStar_add_aStar_lt_one : dStar + aStar < 1 := by
  have := dStar_lt
  have := aStar_lt
  linarith

/-- Second expression for the inversive distance: two disks of radius `a` centred at `±d`. -/
theorem inversive_inner : (2 * dStar ^ 2 - aStar ^ 2) / aStar ^ 2 = Cinv := by
  have ha := aStar_pos
  rw [dStar_sq]
  field_simp
  ring

/-- Third expression for the inversive distance: the unit circle and a disk of radius `a`
centred at distance `d` from the origin. -/
theorem inversive_outer : (1 - dStar ^ 2 + aStar ^ 2) / (2 * aStar) = Cinv := by
  have ha := aStar_pos
  have hq := aStar_quadratic
  rw [dStar_sq, div_eq_iff (by positivity)]
  linear_combination (-1 : ℝ) * hq

/-- The displayed chain of equalities of Sec. S4:
`C = 3/(2 s_*²) - 1 = (2d² - a²)/a² = (1 - d² + a²)/(2a)`. -/
theorem inversive_chain :
    3 / (2 * Real.sin (π / 12) ^ 2) - 1 = (2 * dStar ^ 2 - aStar ^ 2) / aStar ^ 2 ∧
      (2 * dStar ^ 2 - aStar ^ 2) / aStar ^ 2 = (1 - dStar ^ 2 + aStar ^ 2) / (2 * aStar) := by
  rw [Cinv_eq_sin, inversive_inner, inversive_outer]
  exact ⟨rfl, rfl⟩

/-! ### The rescaling `q = e^{π/3}` -/

/-- The rescaling factor `q = e^{π/3}` extracting a concentric annulus of logarithmic width
`π/3`. -/
def qStar : ℝ := Real.exp (π / 3)

theorem qStar_pos : 0 < qStar := Real.exp_pos _

/-- The annulus `q⁻¹ < |z| < 1` has logarithmic width `π/3`. -/
theorem log_qStar : Real.log qStar = π / 3 := Real.log_exp _

theorem qStar_eq : qStar = Real.exp 1 * Real.exp (π / 3 - 1) := by
  rw [qStar, ← Real.exp_add]; ring_nf

theorem qStar_gt : (2.8496 : ℝ) < qStar := by
  have hpi := Real.pi_gt_d6
  have h1 : (0.047197 : ℝ) ≤ π / 3 - 1 := by linarith
  have h3 : 1 + (0.047197 : ℝ) + 0.047197 ^ 2 / 2 ≤ Real.exp (π / 3 - 1) :=
    (Real.quadratic_le_exp_of_nonneg (by norm_num)).trans (Real.exp_le_exp.mpr h1)
  have h4 := Real.exp_one_gt_d9
  rw [qStar_eq]
  nlinarith

theorem qStar_lt : qStar < (2.8497 : ℝ) := by
  have hpi := Real.pi_lt_d6
  have h1 : π / 3 - 1 ≤ (0.047198 : ℝ) := by linarith
  have h3 : Real.exp (π / 3 - 1) ≤ Real.exp 0.047198 := Real.exp_le_exp.mpr h1
  have h5 := Real.exp_bound' (x := (0.047198 : ℝ)) (by norm_num) (by norm_num) (n := 3)
    (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h5
  have h4 := Real.exp_one_lt_d9
  have h6 : 0 < Real.exp (π / 3 - 1) := Real.exp_pos _
  have h7 : 0 < Real.exp 1 := Real.exp_pos _
  rw [qStar_eq]
  nlinarith

/-- After rescaling by `q` the inner disk (centre modulus `qd`, radius `qa`) still lies inside
the unit disk: `q (d + a) < 1`. -/
theorem qStar_mul_lt_one : qStar * (dStar + aStar) < 1 := by
  have hq := qStar_lt
  have hq0 := qStar_pos
  have hd := dStar_lt
  have ha := aStar_lt
  have hd0 := dStar_pos
  have ha0 := aStar_pos
  nlinarith

/-! ### Eq. (S3): `cosh ℓ` -/

/-- The right-hand side of the first equation of (S3): `cosh ℓ = (1 - q²d² + q²a²)/(2qa)`. -/
def coshEll : ℝ := (1 - qStar ^ 2 * dStar ^ 2 + qStar ^ 2 * aStar ^ 2) / (2 * qStar * aStar)

/-- `cosh ℓ` written with the centre modulus `q d` and the radius `q a` of the rescaled inner
disk, i.e. in the form `(1 - Dc² + A²)/(2A)` used for disk automorphisms. -/
theorem coshEll_eq_disk :
    coshEll = (1 - (qStar * dStar) ^ 2 + (qStar * aStar) ^ 2) / (2 * (qStar * aStar)) := by
  unfold coshEll
  ring_nf

/-- `cosh ℓ` in terms of `u = q a` and `C`. -/
theorem coshEll_eq :
    coshEll = (1 - (qStar * aStar) ^ 2 * ((Cinv - 1) / 2)) / (2 * (qStar * aStar)) := by
  unfold coshEll
  rw [dStar_sq]
  ring_nf

theorem qStar_mul_aStar_gt : (0.066236 : ℝ) < qStar * aStar := by
  have hq := qStar_gt
  have ha := aStar_gt
  nlinarith

theorem qStar_mul_aStar_lt : qStar * aStar < (0.06624 : ℝ) := by
  have hq := qStar_lt
  have ha := aStar_lt
  have hq0 := qStar_pos
  have ha0 := aStar_pos
  nlinarith

/-- Lower bound of "`7.20 < cosh ℓ < 7.22`" (Sec. S4, after Eq. (S3)). -/
theorem coshEll_gt : 7.20 < coshEll := by
  have hu := qStar_mul_aStar_lt
  have hu0 : 0 < qStar * aStar := mul_pos qStar_pos aStar_pos
  have hC := Cinv_lt
  have hC' := Cinv_gt
  rw [coshEll_eq, lt_div_iff₀ (by positivity)]
  have h1 : (qStar * aStar) ^ 2 < 0.06624 ^ 2 := by nlinarith
  nlinarith

/-- Upper bound of "`7.20 < cosh ℓ < 7.22`" (Sec. S4, after Eq. (S3)). -/
theorem coshEll_lt : coshEll < 7.22 := by
  have hu := qStar_mul_aStar_gt
  have hu0 : 0 < qStar * aStar := mul_pos qStar_pos aStar_pos
  have hC := Cinv_lt
  have hC' := Cinv_gt
  rw [coshEll_eq, div_lt_iff₀ (by positivity)]
  have h1 : (0.066236 : ℝ) ^ 2 < (qStar * aStar) ^ 2 := by nlinarith
  nlinarith

theorem one_lt_coshEll : 1 < coshEll := lt_trans (by norm_num) coshEll_gt

/-! ### The width `ℓ` -/

/-- The logarithmic width `ℓ` of Eq. (S3), defined by `cosh ℓ = (1 - q²d² + q²a²)/(2qa)`,
`ℓ > 0`. -/
def ellStar : ℝ := Real.arcosh coshEll

/-- First equation of (S3). -/
theorem cosh_ellStar : Real.cosh ellStar = coshEll :=
  Real.cosh_arcosh one_lt_coshEll.le

theorem ellStar_pos : 0 < ellStar := Real.arcosh_pos one_lt_coshEll

theorem exp_eight_thirds_gt : (14.38 : ℝ) < Real.exp (8 / 3) := by
  have h1 : Real.exp (8 / 3) ^ 3 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_gt_d9
  have h3 : (2.718 : ℝ) ^ 8 < Real.exp 1 ^ 8 :=
    pow_lt_pow_left₀ (lt_trans (by norm_num) h2) (by norm_num) (by norm_num)
  have h4 : (14.38 : ℝ) ^ 3 < Real.exp (8 / 3) ^ 3 := by
    rw [h1]; exact lt_trans (by norm_num) h3
  exact lt_of_pow_lt_pow_left₀ 3 (Real.exp_pos _).le h4

theorem cosh_eight_thirds_gt : (7.22 : ℝ) < Real.cosh (8 / 3) := by
  have h1 := exp_eight_thirds_gt
  have h2 : Real.exp (-(8 / 3)) = (Real.exp (8 / 3))⁻¹ := Real.exp_neg _
  have h3 : 0 < Real.exp (8 / 3) := Real.exp_pos _
  rw [Real.cosh_eq, h2, lt_div_iff₀ (by norm_num)]
  have h4 : Real.exp (8 / 3) * (Real.exp (8 / 3))⁻¹ = 1 := mul_inv_cancel₀ h3.ne'
  have h5 : 0 < (Real.exp (8 / 3))⁻¹ := inv_pos.mpr h3
  nlinarith

/-- "Hence `ℓ < 8/3`" (Sec. S4, after Eq. (S3)). -/
theorem ellStar_lt : ellStar < 8 / 3 := by
  by_contra! h
  have h1 : Real.cosh (8 / 3) ≤ Real.cosh ellStar := by
    rw [Real.cosh_le_cosh, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3), abs_of_pos ellStar_pos]
    exact h
  have h2 := cosh_eight_thirds_gt
  have h3 := coshEll_lt
  rw [cosh_ellStar] at h1
  linarith

/-- `ℓ` is the only nonnegative solution of the first equation of (S3). -/
theorem eq_ellStar_of_cosh {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h : Real.cosh ℓ = coshEll) : ℓ = ellStar := by
  rw [ellStar, ← h, Real.arcosh_cosh h0]

theorem sinh_ellStar_pos : 0 < Real.sinh ellStar := Real.sinh_pos_iff.mpr ellStar_pos

theorem sinh_ellStar_sq : Real.sinh ellStar ^ 2 = coshEll ^ 2 - 1 := by
  rw [Real.sinh_sq, cosh_ellStar]

/-! ### Eq. (S3): the factor `λ` -/

/-- The factor `λ` of Eqs. (S2), (S3), defined by `λ sinh ℓ = (1 + q²d² - q²a²)/(2qa)`. -/
def lamStar : ℝ :=
  (1 + qStar ^ 2 * dStar ^ 2 - qStar ^ 2 * aStar ^ 2) / (2 * qStar * aStar * Real.sinh ellStar)

/-- Second equation of (S3). -/
theorem lamStar_mul_sinh : lamStar * Real.sinh ellStar =
    (1 + qStar ^ 2 * dStar ^ 2 - qStar ^ 2 * aStar ^ 2) / (2 * qStar * aStar) := by
  have hs := sinh_ellStar_pos
  have hq := qStar_pos
  have ha := aStar_pos
  unfold lamStar
  field_simp

/-- Second equation of (S3), written with the centre modulus `q d` and the radius `q a` of the
rescaled inner disk, i.e. in the form `(1 + Dc² - A²)/(2A)` used for disk automorphisms. -/
theorem lamStar_mul_sinh_disk : lamStar * Real.sinh ellStar =
    (1 + (qStar * dStar) ^ 2 - (qStar * aStar) ^ 2) / (2 * (qStar * aStar)) := by
  rw [lamStar_mul_sinh]
  ring_nf

/-- `λ` is the only solution of the second equation of (S3). -/
theorem eq_lamStar_of_mul_sinh {lam : ℝ}
    (h : lam * Real.sinh ellStar =
      (1 + qStar ^ 2 * dStar ^ 2 - qStar ^ 2 * aStar ^ 2) / (2 * qStar * aStar)) :
    lam = lamStar :=
  mul_right_cancel₀ sinh_ellStar_pos.ne' (h.trans lamStar_mul_sinh.symm)

/-- "Subtracting the squares of the two expressions gives `λ² = 1 + (C+1)/(2 sinh² ℓ)`". -/
theorem lamStar_sq : lamStar ^ 2 = 1 + (Cinv + 1) / (2 * Real.sinh ellStar ^ 2) := by
  have hs := sinh_ellStar_pos
  have hq := qStar_pos
  have ha := aStar_pos
  have h1 := lamStar_mul_sinh
  have h2 : Real.sinh ellStar ^ 2 + 1 = coshEll ^ 2 := by rw [sinh_ellStar_sq]; ring
  have h3 : (lamStar * Real.sinh ellStar) ^ 2 - coshEll ^ 2 = (Cinv - 1) / 2 := by
    rw [h1, coshEll, dStar_sq]
    field_simp
    ring
  have h4 : lamStar ^ 2 * Real.sinh ellStar ^ 2 = Real.sinh ellStar ^ 2 + (Cinv + 1) / 2 := by
    linear_combination h3 - h2
  have h5 : Real.sinh ellStar ^ 2 ≠ 0 := by positivity
  field_simp
  linear_combination 2 * h4

theorem lamStar_pos : 0 < lamStar := by
  have hs := sinh_ellStar_pos
  have hq := qStar_pos
  have ha := aStar_pos
  have hd := aStar_lt_dStar
  have h1 : qStar ^ 2 * aStar ^ 2 < qStar ^ 2 * dStar ^ 2 := by
    have : aStar ^ 2 < dStar ^ 2 := by nlinarith
    have hq2 : 0 < qStar ^ 2 := by positivity
    nlinarith
  unfold lamStar
  apply div_pos
  · linarith
  · positivity

theorem one_le_lamStar : 1 ≤ lamStar := by
  have h0 := lamStar_pos
  have hC := Cinv_pos
  have hs := sinh_ellStar_pos
  have h1 : 1 ≤ lamStar ^ 2 := by
    rw [lamStar_sq]
    have : 0 ≤ (Cinv + 1) / (2 * Real.sinh ellStar ^ 2) := by positivity
    linarith
  nlinarith

/-- "Hence ... `λ < 10/9`" (Sec. S4, after Eq. (S3)). -/
theorem lamStar_lt : lamStar < 10 / 9 := by
  have h0 := lamStar_pos
  have hC := Cinv_lt
  have hC' := Cinv_pos
  have hs := sinh_ellStar_pos
  have hc := coshEll_gt
  have hs2 : (50.84 : ℝ) < Real.sinh ellStar ^ 2 := by
    rw [sinh_ellStar_sq]; nlinarith
  have h1 : lamStar ^ 2 < (10 / 9) ^ 2 := by
    rw [lamStar_sq]
    have : (Cinv + 1) / (2 * Real.sinh ellStar ^ 2) < 19 / 81 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  nlinarith

/-! ### Eq. (S4) -/

/-- Archimedes' bound `π < 22/7`, used in Eq. (S4). -/
theorem pi_lt_twentytwo_div_seven : π < 22 / 7 := lt_trans Real.pi_lt_d6 (by norm_num)

/-- First half of Eq. (S4): `35π/288 < 55/144` ("where we used `π < 22/7`"). -/
theorem coefficient_pi_term_lt : 35 * π / 288 < 55 / 144 := by
  have := pi_lt_twentytwo_div_seven
  linarith

/-- The arithmetic identity `55/144 + 50/81 = 1295/1296` of Eq. (S4). -/
theorem coefficient_rhs_eq : (55 / 144 + 50 / 81 : ℝ) = 1295 / 1296 := by norm_num

/-- Second half of Eq. (S4): `5λℓ/24 < 50/81`, from `λ < 10/9` and `ℓ < 8/3`. -/
theorem coefficient_lam_term_lt : 5 * lamStar * ellStar / 24 < 50 / 81 := by
  have h1 := lamStar_lt
  have h2 := ellStar_lt
  have h3 := lamStar_pos
  have h4 := ellStar_pos
  have : lamStar * ellStar < 10 / 9 * (8 / 3) := by nlinarith
  linarith

/-- Eq. (S4): `35π/288 + 5λℓ/24 < 55/144 + 50/81 = 1295/1296`. -/
theorem coefficient_lt : 35 * π / 288 + 5 * lamStar * ellStar / 24 < 1295 / 1296 := by
  have h1 := coefficient_pi_term_lt
  have h2 := coefficient_lam_term_lt
  have h3 := coefficient_rhs_eq
  linarith

/-- Eq. (S4), final inequality: the coefficient of `c` is `< 1`. -/
theorem coefficient_lt_one : 35 * π / 288 + 5 * lamStar * ellStar / 24 < 1 :=
  lt_trans coefficient_lt (by norm_num)

/-! ### The pressure integrals used before Eq. (S4) -/

/-- `∫_{2/3}^1 (1 + 1/(4v²)) dv = 11/24`: with the pressure bound (12),
`⟨D⟩_{ψ_v} ≤ (c/12)(1 + 1/(4v²))`, this gives `π ∫_{2/3}^1 ⟨D⟩_{ψ_v} dv ≤ 11πc/288`. -/
theorem integral_pressure_weight : ∫ v in (2 / 3 : ℝ)..1, (1 + 1 / (4 * v ^ 2)) = 11 / 24 := by
  have hpos : ∀ x ∈ Set.uIcc (2 / 3 : ℝ) 1, 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    linarith [hx.1]
  have hderiv : ∀ x ∈ Set.uIcc (2 / 3 : ℝ) 1,
      HasDerivAt (fun v : ℝ => v - 1 / (4 * v)) (1 + 1 / (4 * x ^ 2)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (hpos x hx).ne'
    have h1 : HasDerivAt (fun v : ℝ => 4 * v) 4 x := by
      simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun v : ℝ => v - 1 / (4 * v))
        (1 - (0 * (4 * x) - 1 * 4) / (4 * x) ^ 2) x :=
      (hasDerivAt_id' x).sub ((hasDerivAt_const x (1 : ℝ)).div h1 (by positivity))
    convert h2 using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun v : ℝ => 1 + 1 / (4 * v ^ 2)) MeasureTheory.volume
      (2 / 3) 1 := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx0 : x ≠ 0 := (hpos x hx).ne'
    apply ContinuousAt.continuousWithinAt
    have : (4 * x ^ 2) ≠ 0 := by positivity
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- The pressure weight at `v = 1`: `(1/12)(1 + 1/4) = 5/48` ("`⟨D⟩_{ψ₁} ≤ 5c/48`"). -/
theorem pressure_weight_one : (1 / 12 : ℝ) * (1 + 1 / (4 * 1 ^ 2)) = 5 / 48 := by norm_num

/-- Bookkeeping before Eq. (S4): Casimir term `π/12`, integrated pressure
`π · (1/12) · ∫_{2/3}^1 (1 + 1/(4v²)) dv = 11π/288`, and `2λℓ · 5/48` add up to the coefficient
`35π/288 + 5λℓ/24` of `c`. -/
theorem coefficient_assembly :
    π / 12 + π * ((1 / 12) * ∫ v in (2 / 3 : ℝ)..1, (1 + 1 / (4 * v ^ 2))) +
        2 * lamStar * ellStar * (5 / 48) =
      35 * π / 288 + 5 * lamStar * ellStar / 24 := by
  rw [integral_pressure_weight]; ring

end

end ImpurityBound.Geometry

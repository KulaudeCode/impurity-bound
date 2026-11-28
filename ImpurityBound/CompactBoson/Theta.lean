/-
Module M11 of the formalization of
"Bulk Entanglement Bounds Quantum Impurity Entropy from Below".
-/
import Mathlib

/-!
# The compact boson: theta function, `I⁽³⁾(1/2)`, and the boundary entropies

This file formalizes the mathematics of

* **Sec. S1** of the Supplemental Material ("Third Rényi mutual information of the compact
  boson"): the matrix `Q = (1/√3) (2 -1; -1 2)`, the theta function
  `ϑ(t) = ∑_{v ∈ ℤ²} e^{-π t vᵀ Q v}`, the sentences
  "Changing the sign of one lattice coordinate exchanges `Q` and `Q⁻¹`.  Since `det Q = 1`,
  Poisson resummation gives `ϑ(1/t) = t ϑ(t)`", Eq. (S1)
  `I⁽³⁾(1/2) = (2/9) log 2 + log (R ϑ(R²) / ϑ(1))`, and
  "Since `ϑ(R²) → 1` exponentially fast at large `R`, Eq. (S1) gives
  `I⁽³⁾(1/2) = log R + O(1)`";
* **Eq. (5)** and the section "Bulk entanglement at fixed central charge" of the main text:
  `g_N = 2^{-1/4} √R`, `g_D = 2^{-1/4} / √R`, their exchange under `R ↦ 1/R`,
  `s_N - s_D = log R` (finite at each `R`, divergent as `R → ∞`), `s_D → -∞`
  ("ruling out a lower bound from `c` alone"), "the coefficient of `I⁽³⁾(1/2)` in Eq. (3) must
  be at least `1/2`", "a bound of this form needs an additive correction of at least
  `(log 2)/36` at `c = 1`", and the product-theory remark `1/(2R²) ≤ (c-1)/12` for `c = 2`,
  `R ≥ √6`;
* the claims in the caption of **Fig. 1**: at large radius the slopes of `I⁽³⁾(1/2)` and of
  `-s_D` with respect to `log R` approach `1` and `1/2` (`tendsto_deriv_I3_exp`,
  `deriv_neg_sD_exp`; also in the weaker ratio forms `tendsto_I3_div_log`,
  `tendsto_neg_sD_div_log`).

## What is assumed and what is proved

The only physical input (P10 of the blueprint) is that the compact-boson replica partition
function gives Eq. (S1) and that the Neumann/Dirichlet boundary degeneracies are given by
Eq. (5).  These enter as the *definitions* `I3`, `gN`, `gD`.  Everything else is proved, in
particular the two-dimensional Poisson resummation `theta_inv` (by two applications of the
one-dimensional Poisson summation formula for Gaussians in Mathlib,
`Complex.tsum_exp_neg_quadratic`, after completing the square
`m² - mn + n² = (n - m/2)² + (3/4) m²`; the intermediate double series carries the signs
`(-1)^{km}` and is absolutely summable).

## Remarks on the statements

* `theta t` is defined for every real `t` as a `tsum`; it is the convergent lattice sum for
  `t > 0` (`summable_theta`) and equals the junk value `0` for `t ≤ 0`.  All statements about
  `theta` carry the hypothesis `0 < t` where it is needed.
* `sD_eq` and `log_gN_sub_log_gD` need `0 < R` (for `R < 0` Lean's `√R = 0` and
  `Real.log 0 = 0` would make them false); the blueprint lists them without binders.
* `main_bound_holds_dirichlet` / `main_bound_holds_neumann` check that the bound
  `s_B ≥ -I⁽³⁾(1/2) - c` of Eq. (3) is consistent with the exact conformal boundary entropies
  `log g_D`, `log g_N` of the `c = 1` compact boson for every radius `R > 0`.  This uses the
  numerical estimate `ϑ(1) ≤ 2` (`theta_one_le_two`; in fact `ϑ(1) ≈ 1.16`).
* `theta_sub_one_le` is stated with the (non-optimal) rate `e^{-π t}`; the true rate is
  `e^{-2π t/√3}`, which is faster, so the statement is a correct "exponentially fast" bound.
-/

open Real Filter Topology
open scoped Matrix

namespace ImpurityBound.CompactBoson

/-! ### The quadratic form `Q` -/

/-- `vᵀ Q v` for `Q = (1/√3) !![2,-1;-1,2]`, `v = (m,n)`. -/
noncomputable def qform (v : ℤ × ℤ) : ℝ := 2 / √3 * ((v.1:ℝ)^2 - v.1 * v.2 + (v.2:ℝ)^2)

/-- The matrix `Q = (1/√3) (2 -1; -1 2)` of Sec. S1 (`iQ` is the period matrix of the
three-sheeted cover at cross ratio `1/2`). -/
noncomputable def Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / √3) • !![2, -1; -1, 2]

/-- The sign flip `S = diag(1,-1)` of one lattice coordinate. -/
def S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `qform v` is the quadratic form `vᵀ Q v` of the matrix `Q`. -/
theorem qform_eq_matrix (v : ℤ × ℤ) :
    qform v = ![(v.1 : ℝ), (v.2 : ℝ)] ⬝ᵥ (Q *ᵥ ![(v.1 : ℝ), (v.2 : ℝ)]) := by
  simp [qform, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- `Q` is symmetric. -/
theorem Q_transpose : Qᵀ = Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q]

/-- `det Q = 1` (Sec. S1). -/
theorem Q_det : Q.det = 1 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (√3 : ℝ) ≠ 0 := by positivity
  simp [Q, Matrix.det_fin_two]
  field_simp
  nlinarith

/-- The inverse of `Q` is `(1/√3) (2 1; 1 2)`. -/
theorem Q_inv : Q⁻¹ = (1 / √3) • !![2, 1; 1, 2] := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (√3 : ℝ) ≠ 0 := by positivity
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> nlinarith

/-- "Changing the sign of one lattice coordinate exchanges `Q` and `Q⁻¹`" (Sec. S1). -/
theorem Q_inv_eq_conj : Q⁻¹ = S * Q * S := by
  rw [Q_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, S, Matrix.mul_apply, Fin.sum_univ_two]

/-- `vᵀ Q⁻¹ v` for `v = (m,n)`. -/
noncomputable def qformInv (v : ℤ × ℤ) : ℝ :=
  2 / √3 * ((v.1 : ℝ) ^ 2 + v.1 * v.2 + (v.2 : ℝ) ^ 2)

/-- `qformInv v` is the quadratic form `vᵀ Q⁻¹ v`. -/
theorem qformInv_eq_matrix (v : ℤ × ℤ) :
    qformInv v = ![(v.1 : ℝ), (v.2 : ℝ)] ⬝ᵥ (Q⁻¹ *ᵥ ![(v.1 : ℝ), (v.2 : ℝ)]) := by
  rw [Q_inv]
  simp [qformInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Flipping the sign of the second lattice coordinate turns `vᵀ Q v` into `vᵀ Q⁻¹ v`. -/
theorem qform_flip (v : ℤ × ℤ) : qform (v.1, -v.2) = qformInv v := by
  simp [qform, qformInv]

theorem qform_zero : qform 0 = 0 := by simp [qform]

theorem sqrt_three_pos : (0 : ℝ) < √3 := by positivity

/-- `vᵀ Q v ≥ (m² + n²)/√3`. -/
theorem qform_ge (v : ℤ × ℤ) : 1 / √3 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) ≤ qform v := by
  have h3 : (0 : ℝ) < 1 / √3 := by positivity
  have : qform v - 1 / √3 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)
      = 1 / √3 * ((v.1 : ℝ) - v.2) ^ 2 := by
    unfold qform; ring
  have h2 : 0 ≤ 1 / √3 * ((v.1 : ℝ) - v.2) ^ 2 := by positivity
  linarith

theorem qform_nonneg (v : ℤ × ℤ) : 0 ≤ qform v :=
  le_trans (by positivity) (qform_ge v)

/-- The shortest nonzero lattice vectors have `vᵀ Q v = 2/√3 ≥ 1`. -/
theorem one_le_qform {v : ℤ × ℤ} (hv : v ≠ 0) : 1 ≤ qform v := by
  obtain ⟨m, n⟩ := v
  have hint : (1 : ℤ) ≤ m ^ 2 - m * n + n ^ 2 := by
    have hmn : m ≠ 0 ∨ n ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hv (by simp [h.1, h.2])
    rcases hmn with h | h
    · have : 0 < m ^ 2 := by positivity
      nlinarith [sq_nonneg (m - n), sq_nonneg n, sq_nonneg (2 * n - m)]
    · have : 0 < n ^ 2 := by positivity
      nlinarith [sq_nonneg (m - n), sq_nonneg m, sq_nonneg (2 * m - n)]
  have hreal : (1 : ℝ) ≤ (m : ℝ) ^ 2 - m * n + (n : ℝ) ^ 2 := by exact_mod_cast hint
  have h3 : (1 : ℝ) ≤ 2 / √3 := by
    rw [le_div_iff₀ sqrt_three_pos, one_mul]
    have : (√3 : ℝ) ≤ √4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : (√4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  unfold qform
  simp only
  nlinarith

/-! ### One-dimensional Gaussian sums -/

/-- Two-sided geometric series over `ℤ`: `∑ₙ x^{|n|} = (1+x)/(1-x)`. -/
theorem hasSum_pow_natAbs {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n : ℤ => x ^ n.natAbs) ((1 + x) / (1 - x)) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  have hA : HasSum (fun n : ℕ => (fun n : ℤ => x ^ n.natAbs) (n : ℤ)) (1 - x)⁻¹ := by
    refine hg.congr_fun (fun n => ?_)
    simp
  have hB : HasSum (fun n : ℕ => (fun n : ℤ => x ^ n.natAbs) (-((n : ℤ) + 1)))
      (x * (1 - x)⁻¹) := by
    refine (hg.mul_left x).congr_fun (fun n => ?_)
    have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    simp only [this, pow_succ']
  have hx : (1 - x) ≠ 0 := by linarith
  have hsum := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => x ^ n.natAbs) hA hB
  have he : (1 - x)⁻¹ + x * (1 - x)⁻¹ = (1 + x) / (1 - x) := by
    field_simp
  rwa [he] at hsum

theorem exp_neg_mul_int_sq_le {c : ℝ} (hc : 0 ≤ c) (n : ℤ) :
    Real.exp (-c * (n : ℝ) ^ 2) ≤ Real.exp (-c) ^ n.natAbs := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h1 : ((n.natAbs : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have habs : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by simp
    have h2 : (n : ℝ) ^ 2 = ((n.natAbs : ℕ) : ℝ) ^ 2 := by
      rw [habs, sq_abs]
    rw [h2]
    have h3 : (1 : ℝ) ≤ (n.natAbs : ℝ) ∨ (n.natAbs : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos n.natAbs with h | h
      · right; simp [h]
      · left; exact_mod_cast h
    rcases h3 with h | h
    · nlinarith
    · rw [h]; norm_num
  nlinarith

theorem summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hx0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hx1 : Real.exp (-c) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  exact Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le)
    (exp_neg_mul_int_sq_le hc.le) (hasSum_pow_natAbs hx0 hx1).summable

theorem tsum_exp_neg_mul_int_sq_le {c : ℝ} (hc : 0 < c) :
    ∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2) ≤ (1 + Real.exp (-c)) / (1 - Real.exp (-c)) := by
  have hx0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hx1 : Real.exp (-c) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  exact hasSum_le (exp_neg_mul_int_sq_le hc.le) (summable_exp_neg_mul_int_sq hc).hasSum
    (hasSum_pow_natAbs hx0 hx1)

/-! ### The theta function -/

/-- The theta function `ϑ(t) = ∑_{v ∈ ℤ²} e^{-π t vᵀ Q v}` of Sec. S1.  (For `t ≤ 0` the series
diverges and `theta t` is the junk value `0`.) -/
noncomputable def theta (t : ℝ) : ℝ := ∑' v : ℤ × ℤ, Real.exp (-π * t * qform v)

theorem exp_qform_le {t : ℝ} (ht : 0 ≤ t) (v : ℤ × ℤ) :
    Real.exp (-π * t * qform v) ≤
      Real.exp (-(π * t / √3) * (v.1 : ℝ) ^ 2) * Real.exp (-(π * t / √3) * (v.2 : ℝ) ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := qform_ge v
  have hpt : 0 ≤ π * t := by positivity
  have : -(π * t / √3) * (v.1 : ℝ) ^ 2 + -(π * t / √3) * (v.2 : ℝ) ^ 2
      = -(π * t) * (1 / √3 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) := by ring
  rw [this]
  nlinarith

/-- The lattice sum defining `ϑ(t)` converges (absolutely) for `t > 0`. -/
theorem summable_theta {t : ℝ} (ht : 0 < t) :
    Summable (fun v : ℤ × ℤ => Real.exp (-π * t * qform v)) := by
  have hc : 0 < π * t / √3 := by positivity
  have h1 := summable_exp_neg_mul_int_sq hc
  exact Summable.of_nonneg_of_le (fun v => (Real.exp_pos _).le) (exp_qform_le ht.le)
    (h1.mul_of_nonneg h1 (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le))

/-- `ϑ(t) ≥ 1` (the term `v = 0`). -/
theorem one_le_theta {t : ℝ} (ht : 0 < t) : 1 ≤ theta t := by
  have h := (summable_theta ht).le_tsum (0 : ℤ × ℤ) (fun v _ => (Real.exp_pos _).le)
  simpa [qform_zero, theta] using h

theorem theta_pos {t : ℝ} (ht : 0 < t) : 0 < theta t := lt_of_lt_of_le one_pos (one_le_theta ht)

/-- An explicit upper bound for `ϑ(t)` by the square of a geometric series. -/
theorem theta_le_sq {t : ℝ} (ht : 0 < t) :
    theta t ≤ ((1 + Real.exp (-(π * t / √3))) / (1 - Real.exp (-(π * t / √3)))) ^ 2 := by
  have hc : 0 < π * t / √3 := by positivity
  have h1 := summable_exp_neg_mul_int_sq hc
  have hprod := h1.mul_of_nonneg h1 (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
  have hle : theta t ≤ ∑' v : ℤ × ℤ, Real.exp (-(π * t / √3) * (v.1 : ℝ) ^ 2) *
      Real.exp (-(π * t / √3) * (v.2 : ℝ) ^ 2) :=
    (summable_theta ht).tsum_le_tsum (exp_qform_le ht.le) hprod
  have heq : ∑' v : ℤ × ℤ, Real.exp (-(π * t / √3) * (v.1 : ℝ) ^ 2) *
      Real.exp (-(π * t / √3) * (v.2 : ℝ) ^ 2)
      = (∑' n : ℤ, Real.exp (-(π * t / √3) * (n : ℝ) ^ 2)) ^ 2 := by
    rw [sq, h1.tsum_mul_tsum h1 hprod]
  rw [heq] at hle
  refine hle.trans ?_
  have h2 := tsum_exp_neg_mul_int_sq_le hc
  have h0 : 0 ≤ ∑' n : ℤ, Real.exp (-(π * t / √3) * (n : ℝ) ^ 2) :=
    tsum_nonneg (fun n => (Real.exp_pos _).le)
  exact pow_le_pow_left₀ h0 h2 2

theorem exp_neg_pi_div_sqrt_three_le : Real.exp (-(π / √3)) ≤ 1 / 6 := by
  have h1 : (9 / 5 : ℝ) ≤ π / √3 := by
    rw [le_div_iff₀ sqrt_three_pos]
    have hs : (√3 : ℝ) ≤ 1.74 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have := Real.pi_gt_d2
    nlinarith
  have h2 : (6 : ℝ) ≤ Real.exp (9 / 5) := by
    have := Real.sum_le_exp_of_nonneg (x := (9 / 5 : ℝ)) (by norm_num) 7
    refine le_trans ?_ this
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [Real.exp_neg, one_div]
  apply inv_anti₀ (by norm_num)
  exact h2.trans (Real.exp_le_exp.mpr h1)

/-- The numerical bound `ϑ(1) ≤ 2` (in fact `ϑ(1) ≈ 1.16`). -/
theorem theta_one_le_two : theta 1 ≤ 2 := by
  have h := theta_le_sq (t := 1) one_pos
  rw [mul_one] at h
  set x := Real.exp (-(π / √3)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx6 : x ≤ 1 / 6 := exp_neg_pi_div_sqrt_three_le
  have h1 : (1 + x) / (1 - x) ≤ 7 / 5 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h0 : 0 ≤ (1 + x) / (1 - x) := by
    apply div_nonneg <;> linarith
  have : ((1 + x) / (1 - x)) ^ 2 ≤ (7 / 5) ^ 2 := pow_le_pow_left₀ h0 h1 2
  norm_num at this
  linarith

/-! ### Poisson resummation -/

theorem cexp_neg_pi_I_int (j : ℤ) :
    Complex.exp (-(π * Complex.I * (j : ℂ))) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
  have h1 : -(π * Complex.I * (j : ℂ)) = (j : ℂ) * (-(π * Complex.I)) := by ring
  rw [h1, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  push_cast
  norm_num

/-- One-dimensional Poisson summation for a Gaussian shifted by a half-integer:
`∑ₘ e^{-π s (m - n/2)²} = s^{-1/2} ∑ₖ (-1)^{kn} e^{-π k²/s}`. -/
theorem poisson_half_shift {s : ℝ} (hs : 0 < s) (n : ℤ) :
    ∑' m : ℤ, Real.exp (-π * s * ((m : ℝ) - n / 2) ^ 2)
      = 1 / √s * ∑' k : ℤ, (-1 : ℝ) ^ (k * n) * Real.exp (-π / s * (k : ℝ) ^ 2) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have key := Complex.tsum_exp_neg_quadratic (a := (s : ℂ)) (by simpa using hs)
    ((s : ℂ) * n / 2)
  have hL : ∀ m : ℤ,
      Complex.exp (-π * (s : ℂ) * (m : ℂ) ^ 2 + 2 * π * ((s : ℂ) * n / 2) * m)
        = ((Real.exp (π * s * (n : ℝ) ^ 2 / 4) *
            Real.exp (-π * s * ((m : ℝ) - n / 2) ^ 2) : ℝ) : ℂ) := by
    intro m
    rw [← Real.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hR : ∀ k : ℤ,
      Complex.exp (-π / (s : ℂ) * ((k : ℂ) + Complex.I * ((s : ℂ) * n / 2)) ^ 2)
        = ((Real.exp (π * s * (n : ℝ) ^ 2 / 4) *
            ((-1 : ℝ) ^ (k * n) * Real.exp (-π / s * (k : ℝ) ^ 2)) : ℝ) : ℂ) := by
    intro k
    have e1 : -π / (s : ℂ) * ((k : ℂ) + Complex.I * ((s : ℂ) * n / 2)) ^ 2
        = ((π * s * (n : ℝ) ^ 2 / 4 : ℝ) : ℂ) + (-(π * Complex.I * ((k * n : ℤ) : ℂ))
            + ((-π / s * (k : ℝ) ^ 2 : ℝ) : ℂ)) := by
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e1, Complex.exp_add, Complex.exp_add, cexp_neg_pi_I_int]
    push_cast
    ring
  simp_rw [hL, hR] at key
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum] at key
  have hpow : (s : ℂ) ^ (1 / 2 : ℂ) = ((√s : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs.le]
    push_cast
    rfl
  rw [hpow] at key
  have key' : ∑' m : ℤ, Real.exp (π * s * (n : ℝ) ^ 2 / 4) *
        Real.exp (-π * s * ((m : ℝ) - n / 2) ^ 2)
      = 1 / √s * ∑' k : ℤ, Real.exp (π * s * (n : ℝ) ^ 2 / 4) *
        ((-1 : ℝ) ^ (k * n) * Real.exp (-π / s * (k : ℝ) ^ 2)) := by
    exact_mod_cast key
  rw [tsum_mul_left, tsum_mul_left] at key'
  have hE : Real.exp (π * s * (n : ℝ) ^ 2 / 4) ≠ 0 := (Real.exp_pos _).ne'
  have := mul_left_cancel₀ hE (by rw [key']; ring :
    Real.exp (π * s * (n : ℝ) ^ 2 / 4) * ∑' m : ℤ, Real.exp (-π * s * ((m : ℝ) - n / 2) ^ 2)
      = Real.exp (π * s * (n : ℝ) ^ 2 / 4) *
        (1 / √s * ∑' k : ℤ, (-1 : ℝ) ^ (k * n) * Real.exp (-π / s * (k : ℝ) ^ 2)))
  exact this

/-- The intermediate signed double series in the proof of `theta_inv` is absolutely summable. -/
theorem summable_sign_gauss {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Summable (Function.uncurry fun (m k : ℤ) =>
      (-1 : ℝ) ^ (k * m) * (Real.exp (-a * (k : ℝ) ^ 2) * Real.exp (-b * (m : ℝ) ^ 2))) := by
  have h1 := summable_exp_neg_mul_int_sq ha
  have h2 := summable_exp_neg_mul_int_sq hb
  have hprod := h2.mul_of_nonneg h1 (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
  refine Summable.of_norm_bounded hprod (fun p => ?_)
  obtain ⟨m, k⟩ := p
  simp only [Function.uncurry_apply_pair, norm_mul, norm_zpow, norm_neg, norm_one,
    _root_.one_zpow, one_mul, Real.norm_eq_abs, Real.abs_exp]
  rw [mul_comm]

/-- **Poisson resummation** (Sec. S1): `ϑ(1/t) = t ϑ(t)` for `t > 0`. -/
theorem theta_inv {t : ℝ} (ht : 0 < t) : theta (1 / t) = t * theta t := by
  have h3 : (0 : ℝ) < √3 := sqrt_three_pos
  have h3sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set s : ℝ := 2 / (√3 * t) with hs_def
  have hs : 0 < s := by positivity
  set s₂ : ℝ := 2 * t / √3 with hs₂_def
  have hs₂ : 0 < s₂ := by positivity
  have hterm1 : ∀ m n : ℤ, Real.exp (-π * (1 / t) * qform (m, n))
      = Real.exp (-π / s₂ * (m : ℝ) ^ 2) * Real.exp (-π * s * ((n : ℝ) - m / 2) ^ 2) := by
    intro m n
    rw [← Real.exp_add]
    congr 1
    simp only [qform, hs_def, hs₂_def]
    field_simp
    linear_combination ((m : ℝ) ^ 2) * h3sq
  have hterm2 : ∀ k j : ℤ,
      Real.exp (-π / s * (k : ℝ) ^ 2) * Real.exp (-π * s₂ * ((j : ℝ) - k / 2) ^ 2)
        = Real.exp (-π * t * qform (k, j)) := by
    intro k j
    rw [← Real.exp_add]
    congr 1
    simp only [qform, hs_def, hs₂_def]
    field_simp
    ring_nf
    rw [h3sq]
    ring
  -- the intermediate signed double series
  have hF : Summable (Function.uncurry fun (m k : ℤ) =>
      (-1 : ℝ) ^ (k * m) *
        (Real.exp (-π / s * (k : ℝ) ^ 2) * Real.exp (-π / s₂ * (m : ℝ) ^ 2))) := by
    have := summable_sign_gauss (a := π / s) (b := π / s₂) (by positivity) (by positivity)
    simpa only [neg_div] using this
  have step1 : theta (1 / t) = ∑' m : ℤ, ∑' n : ℤ, Real.exp (-π * (1 / t) * qform (m, n)) :=
    (summable_theta (one_div_pos.mpr ht)).tsum_prod
  have step2 : ∀ m : ℤ, ∑' n : ℤ, Real.exp (-π * (1 / t) * qform (m, n))
      = 1 / √s * ∑' k : ℤ, (-1 : ℝ) ^ (k * m) *
          (Real.exp (-π / s * (k : ℝ) ^ 2) * Real.exp (-π / s₂ * (m : ℝ) ^ 2)) := by
    intro m
    simp_rw [hterm1]
    rw [tsum_mul_left, poisson_half_shift hs m]
    have : ∀ k : ℤ, (-1 : ℝ) ^ (k * m) *
          (Real.exp (-π / s * (k : ℝ) ^ 2) * Real.exp (-π / s₂ * (m : ℝ) ^ 2))
        = ((-1 : ℝ) ^ (k * m) * Real.exp (-π / s * (k : ℝ) ^ 2)) *
            Real.exp (-π / s₂ * (m : ℝ) ^ 2) := by
      intro k; ring
    simp_rw [this]
    rw [tsum_mul_right]
    ring
  have step5 : ∀ k : ℤ, ∑' m : ℤ, (-1 : ℝ) ^ (k * m) *
          (Real.exp (-π / s * (k : ℝ) ^ 2) * Real.exp (-π / s₂ * (m : ℝ) ^ 2))
      = √s₂ * ∑' j : ℤ, Real.exp (-π * t * qform (k, j)) := by
    intro k
    have hP := poisson_half_shift hs₂ k
    have hsq : (0 : ℝ) < √s₂ := Real.sqrt_pos.mpr hs₂
    have hP' : ∑' m : ℤ, (-1 : ℝ) ^ (m * k) * Real.exp (-π / s₂ * (m : ℝ) ^ 2)
        = √s₂ * ∑' j : ℤ, Real.exp (-π * s₂ * ((j : ℝ) - k / 2) ^ 2) := by
      rw [hP]; field_simp
    have : ∀ m : ℤ, (-1 : ℝ) ^ (k * m) *
          (Real.exp (-π / s * (k : ℝ) ^ 2) * Real.exp (-π / s₂ * (m : ℝ) ^ 2))
        = Real.exp (-π / s * (k : ℝ) ^ 2) *
            ((-1 : ℝ) ^ (m * k) * Real.exp (-π / s₂ * (m : ℝ) ^ 2)) := by
      intro m; rw [mul_comm k m]; ring
    simp_rw [this]
    rw [tsum_mul_left, hP']
    simp_rw [← hterm2 k]
    rw [tsum_mul_left]
    ring
  have hroot : 1 / √s * √s₂ = t := by
    have h1 : s₂ = t ^ 2 * s := by
      rw [hs_def, hs₂_def]; field_simp
    have hsq : (0 : ℝ) < √s := Real.sqrt_pos.mpr hs
    rw [h1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    field_simp
  calc theta (1 / t)
      = ∑' m : ℤ, ∑' n : ℤ, Real.exp (-π * (1 / t) * qform (m, n)) := step1
    _ = ∑' m : ℤ, 1 / √s * ∑' k : ℤ, (-1 : ℝ) ^ (k * m) *
          (Real.exp (-π / s * (k : ℝ) ^ 2) * Real.exp (-π / s₂ * (m : ℝ) ^ 2)) :=
        tsum_congr step2
    _ = 1 / √s * ∑' m : ℤ, ∑' k : ℤ, (-1 : ℝ) ^ (k * m) *
          (Real.exp (-π / s * (k : ℝ) ^ 2) * Real.exp (-π / s₂ * (m : ℝ) ^ 2)) := tsum_mul_left
    _ = 1 / √s * ∑' k : ℤ, ∑' m : ℤ, (-1 : ℝ) ^ (k * m) *
          (Real.exp (-π / s * (k : ℝ) ^ 2) * Real.exp (-π / s₂ * (m : ℝ) ^ 2)) := by
        rw [hF.tsum_comm]
    _ = 1 / √s * ∑' k : ℤ, √s₂ * ∑' j : ℤ, Real.exp (-π * t * qform (k, j)) := by
        rw [tsum_congr step5]
    _ = 1 / √s * (√s₂ * ∑' k : ℤ, ∑' j : ℤ, Real.exp (-π * t * qform (k, j))) := by
        rw [tsum_mul_left]
    _ = 1 / √s * (√s₂ * theta t) := by
        rw [theta, (summable_theta ht).tsum_prod]
    _ = t * theta t := by rw [← mul_assoc, hroot]

/-- `ϑ` is also the theta function of `Q⁻¹` (relabel `n ↦ -n`). -/
theorem theta_eq_tsum_qformInv (t : ℝ) :
    theta t = ∑' v : ℤ × ℤ, Real.exp (-π * t * qformInv v) := by
  have := (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)).tsum_eq
    (fun v : ℤ × ℤ => Real.exp (-π * t * qform v))
  rw [theta, ← this]
  refine tsum_congr (fun v => ?_)
  rw [← qform_flip]
  rfl

/-- Poisson resummation in its lattice form: the theta series of `Q` at `1/t` is
`t (det Q)^{-1/2} = t` times the theta series of the dual form `Q⁻¹` at `t`. -/
theorem theta_poisson {t : ℝ} (ht : 0 < t) :
    ∑' v : ℤ × ℤ, Real.exp (-π * (1 / t) * qform v)
      = t * ∑' v : ℤ × ℤ, Real.exp (-π * t * qformInv v) := by
  rw [← theta_eq_tsum_qformInv]; exact theta_inv ht

/-! ### `ϑ(t) → 1` exponentially fast -/

/-- Explicit form of `theta_sub_one_le`: `ϑ(t) - 1 ≤ e^π ϑ(1) e^{-π t}` for `t ≥ 1`. -/
theorem theta_sub_one_le_exp {t : ℝ} (ht : 1 ≤ t) :
    theta t - 1 ≤ Real.exp π * theta 1 * Real.exp (-π * t) := by
  classical
  have ht0 : 0 < t := by linarith
  have hsum := summable_theta ht0
  have hsum1 := summable_theta one_pos
  have hsplit : theta t = 1 + ∑' v : ℤ × ℤ, if v = 0 then 0 else Real.exp (-π * t * qform v) := by
    have := hsum.tsum_eq_add_tsum_ite (0 : ℤ × ℤ)
    simpa [theta, qform_zero] using this
  have hle : ∀ v : ℤ × ℤ, (if v = 0 then 0 else Real.exp (-π * t * qform v))
      ≤ Real.exp (-π * (t - 1)) * Real.exp (-π * 1 * qform v) := by
    intro v
    split_ifs with hv
    · positivity
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hq := one_le_qform hv
      have hpi := Real.pi_pos
      nlinarith [mul_nonneg (mul_nonneg hpi.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr hq)]
  have hsum_ite : Summable fun v : ℤ × ℤ => if v = 0 then 0 else Real.exp (-π * t * qform v) := by
    refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) hsum
    · split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le
    · split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
  have h2 := hsum_ite.tsum_le_tsum hle (hsum1.mul_left _)
  rw [tsum_mul_left] at h2
  have h3 : Real.exp (-π * (t - 1)) = Real.exp π * Real.exp (-π * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have : theta 1 = ∑' v : ℤ × ℤ, Real.exp (-π * 1 * qform v) := rfl
  rw [← this, h3] at h2
  linarith

/-- "`ϑ(R²) → 1` exponentially fast at large `R`" (Sec. S1): `0 ≤ ϑ(t) - 1 ≤ K e^{-π t}` for
`t ≥ 1` (the lower bound is `one_le_theta`). -/
theorem theta_sub_one_le : ∃ K, ∀ t ≥ 1, theta t - 1 ≤ K * Real.exp (-π * t) :=
  ⟨Real.exp π * theta 1, fun _ ht => theta_sub_one_le_exp ht⟩

/-- `ϑ(t) → 1` as `t → ∞`. -/
theorem tendsto_theta_atTop : Tendsto theta atTop (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ => 1 + Real.exp π * theta 1 * Real.exp (-π * t)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-π * t)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop Real.pi_pos)
      refine this.congr (fun t => ?_)
      simp
    simpa using (h1.const_mul (Real.exp π * theta 1)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact one_le_theta (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have := theta_sub_one_le_exp ht
    linarith

/-! ### Eq. (S1): the third Rényi mutual information at cross ratio `1/2` -/

/-- Eq. (S1), taken as the definition of `I⁽³⁾(1/2)` for the compact boson at radius `R`
(in units of the self-dual radius). -/
noncomputable def I3 (R : ℝ) : ℝ := 2 / 9 * Real.log 2 + Real.log (R * theta (R ^ 2) / theta 1)

theorem I3_eq {R : ℝ} (hR : 0 < R) :
    I3 R = 2 / 9 * Real.log 2 + Real.log R + Real.log (theta (R ^ 2)) - Real.log (theta 1) := by
  have h1 := theta_pos (t := R ^ 2) (by positivity)
  have h2 := theta_pos one_pos
  rw [I3, Real.log_div (by positivity) h2.ne', Real.log_mul hR.ne' h1.ne']
  ring

/-- The replica partition function "gives the factor `ϑ(R²) ϑ(R⁻²) / ϑ(1)²` in
`exp[2 I⁽³⁾(1/2)]`" (Sec. S1); `2^{4/9}` is the conformal prefactor of the twist-field four-point
function. -/
theorem exp_two_I3 {R : ℝ} (hR : 0 < R) :
    Real.exp (2 * I3 R) =
      2 ^ ((4 : ℝ) / 9) * (theta (R ^ 2) * theta ((R ^ 2)⁻¹) / theta 1 ^ 2) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have h1 := theta_pos hR2
  have h2 := theta_pos one_pos
  have hinv : theta ((R ^ 2)⁻¹) = R ^ 2 * theta (R ^ 2) := by
    rw [← one_div, theta_inv hR2]
  have hX : 0 < R * theta (R ^ 2) / theta 1 := by positivity
  rw [I3, hinv, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have : 2 * (2 / 9 * Real.log 2 + Real.log (R * theta (R ^ 2) / theta 1))
      = Real.log 2 * (4 / 9) + (Real.log (R * theta (R ^ 2) / theta 1)
        + Real.log (R * theta (R ^ 2) / theta 1)) := by ring
  rw [this, Real.exp_add, Real.exp_add, Real.exp_log hX]
  field_simp

/-- "At `R = 1`, `I⁽³⁾(1/2) = (2/9) log 2`". -/
theorem I3_one : I3 1 = 2 / 9 * Real.log 2 := by
  have h2 := theta_pos one_pos
  simp [I3, h2.ne']

/-- T-duality `R ↦ 1/R` leaves `I⁽³⁾(1/2)` invariant (a consequence of Poisson resummation). -/
theorem I3_inv {R : ℝ} (hR : 0 < R) : I3 (1 / R) = I3 R := by
  have hR2 : 0 < R ^ 2 := by positivity
  have h : theta ((1 / R) ^ 2) = R ^ 2 * theta (R ^ 2) := by
    rw [_root_.one_div_pow, theta_inv hR2]
  rw [I3, I3, h]
  congr 2
  field_simp

/-- "Eq. (S1) gives `I⁽³⁾(1/2) = log R + O(1)`" at large `R`; in fact
`I⁽³⁾(1/2) - log R → (2/9) log 2 - log ϑ(1)`. -/
theorem tendsto_I3_sub_log :
    Tendsto (fun R => I3 R - Real.log R) atTop
      (𝓝 (2 / 9 * Real.log 2 - Real.log (theta 1))) := by
  have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have h1 : Tendsto (fun R : ℝ => theta (R ^ 2)) atTop (𝓝 1) := tendsto_theta_atTop.comp hsq
  have h2 : Tendsto (fun R : ℝ => Real.log (theta (R ^ 2))) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at this
    exact this
  have h3 : Tendsto (fun R : ℝ => 2 / 9 * Real.log 2 + Real.log (theta (R ^ 2))
      - Real.log (theta 1)) atTop (𝓝 (2 / 9 * Real.log 2 - Real.log (theta 1))) := by
    simpa using (h2.const_add (2 / 9 * Real.log 2)).sub_const (Real.log (theta 1))
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [I3_eq hR]
  ring

/-- `I⁽³⁾(1/2) ≥ (2/9) log 2 + log R - log ϑ(1)` for every `R > 0`. -/
theorem I3_ge_log {R : ℝ} (hR : 0 < R) :
    2 / 9 * Real.log 2 + Real.log R - Real.log (theta 1) ≤ I3 R := by
  rw [I3_eq hR]
  have := Real.log_nonneg (one_le_theta (t := R ^ 2) (by positivity))
  linarith

theorem log_theta_one_le : Real.log (theta 1) ≤ Real.log 2 :=
  Real.log_le_log (theta_pos one_pos) theta_one_le_two

/-- `I⁽³⁾(1/2) ≥ (2/9) log 2 + |log R| - log ϑ(1)` for every `R > 0` (by T-duality). -/
theorem I3_ge_abs_log {R : ℝ} (hR : 0 < R) :
    2 / 9 * Real.log 2 + |Real.log R| - Real.log (theta 1) ≤ I3 R := by
  have h1 := I3_ge_log hR
  have h2 := I3_ge_log (R := 1 / R) (by positivity)
  rw [I3_inv hR, one_div, Real.log_inv] at h2
  rcases abs_cases (Real.log R) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- Fig. 1: at large radius the slope of `I⁽³⁾(1/2)` with respect to `log R` approaches one
(ratio form; see `tendsto_I3_sub_log` for the sharper statement). -/
theorem tendsto_I3_div_log : Tendsto (fun R => I3 R / Real.log R) atTop (𝓝 1) := by
  have h1 : Tendsto (fun R : ℝ => (I3 R - Real.log R) / Real.log R) atTop (𝓝 0) :=
    tendsto_I3_sub_log.div_atTop Real.tendsto_log_atTop
  have h2 : Tendsto (fun R : ℝ => 1 + (I3 R - Real.log R) / Real.log R) atTop (𝓝 1) := by
    have := h1.const_add 1
    rwa [add_zero] at this
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  have : 0 < Real.log R := Real.log_pos hR
  field_simp
  ring

/-! ### Eq. (5): Neumann and Dirichlet boundary degeneracies -/

/-- Eq. (5): the Neumann boundary degeneracy `g_N = 2^{-1/4} √R`. -/
noncomputable def gN (R : ℝ) : ℝ := 2 ^ (-(1 : ℝ) / 4) * √R

/-- Eq. (5): the Dirichlet boundary degeneracy `g_D = 2^{-1/4} / √R`. -/
noncomputable def gD (R : ℝ) : ℝ := 2 ^ (-(1 : ℝ) / 4) / √R

/-- "The Neumann and Dirichlet boundary degeneracies are exchanged under `R ↦ 1/R`". -/
theorem gN_inv (R : ℝ) : gN (1 / R) = gD R := by
  rw [gN, gD, one_div, Real.sqrt_inv]
  exact (div_eq_mul_inv _ _).symm

/-- "The Neumann and Dirichlet boundary degeneracies are exchanged under `R ↦ 1/R`". -/
theorem gD_inv (R : ℝ) : gD (1 / R) = gN R := by
  rw [gN, gD, one_div, Real.sqrt_inv]
  exact div_inv_eq_mul _ _

theorem gN_pos {R : ℝ} (hR : 0 < R) : 0 < gN R :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.sqrt_pos.mpr hR)

theorem gD_pos {R : ℝ} (hR : 0 < R) : 0 < gD R :=
  div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.sqrt_pos.mpr hR)

/-- The Neumann boundary entropy `s_N = log g_N = (1/2) log R - (1/4) log 2`. -/
theorem log_gN {R : ℝ} (hR : 0 < R) :
    Real.log (gN R) = 1 / 2 * Real.log R - 1 / 4 * Real.log 2 := by
  have hs : 0 < √R := Real.sqrt_pos.mpr hR
  have h2 : (0 : ℝ) < 2 ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  rw [gN, Real.log_mul h2.ne' hs.ne', Real.log_rpow (by norm_num), Real.log_sqrt hR.le]
  ring

/-- The Dirichlet boundary entropy `s_D = log g_D = -(1/2) log R - (1/4) log 2`. -/
theorem sD_eq {R : ℝ} (hR : 0 < R) :
    Real.log (gD R) = -(1 / 2) * Real.log R - 1 / 4 * Real.log 2 := by
  have hs : 0 < √R := Real.sqrt_pos.mpr hR
  have h2 : (0 : ℝ) < 2 ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  rw [gD, Real.log_div h2.ne' hs.ne', Real.log_rpow (by norm_num), Real.log_sqrt hR.le]
  ring

/-- "At `R = 1` … `-s_D = (1/4) log 2`". -/
theorem sD_one : Real.log (gD 1) = -(1 / 4) * Real.log 2 := by
  rw [sD_eq one_pos, Real.log_one]; ring

/-- "The entropy loss `s_N - s_D = log(g_N/g_D) = log R`". -/
theorem log_gN_sub_log_gD {R : ℝ} (hR : 0 < R) :
    Real.log (gN R) - Real.log (gD R) = Real.log R := by
  rw [log_gN hR, sD_eq hR]; ring

theorem gN_div_gD {R : ℝ} (hR : 0 < R) : gN R / gD R = R := by
  have hs : 0 < √R := Real.sqrt_pos.mpr hR
  have h2 : (0 : ℝ) < 2 ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  rw [gN, gD]
  field_simp
  exact Real.sq_sqrt hR.le

/-- "The entropy loss `s_N - s_D = log(g_N/g_D) = log R`". -/
theorem log_gN_div_gD {R : ℝ} (hR : 0 < R) : Real.log (gN R / gD R) = Real.log R := by
  rw [gN_div_gD hR]

/-- The entropy loss `s_N - s_D` "diverges as `R → ∞`". -/
theorem tendsto_entropy_loss :
    Tendsto (fun R => Real.log (gN R) - Real.log (gD R)) atTop atTop := by
  refine Real.tendsto_log_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [log_gN_sub_log_gD hR]

/-- "In this limit `s_D → -∞` at fixed `c = 1`". -/
theorem tendsto_sD : Tendsto (fun R => Real.log (gD R)) atTop atBot := by
  have h1 : Tendsto (fun R : ℝ => -(1 / 2 * Real.log R) + -(1 / 4 * Real.log 2)) atTop atBot :=
    tendsto_atBot_add_const_right _ _
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.const_mul_atTop (by norm_num)))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [sD_eq hR]
  ring

/-- "… ruling out a lower bound from `c` alone": no constant bounds the Dirichlet boundary
entropy of the `c = 1` compact bosons from below. -/
theorem no_lower_bound_from_c : ¬ ∃ K : ℝ, ∀ R ≥ 1, K ≤ Real.log (gD R) := by
  rintro ⟨K, hK⟩
  have h := (tendsto_atBot.mp tendsto_sD (K - 1)).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨R, h1, h2⟩ := h.exists
  have := hK R h2
  linarith

/-- Fig. 1: the slope of `-s_D` with respect to `log R` approaches one-half (ratio form; by
`sD_eq`, `-s_D = (1/2) log R + (1/4) log 2` exactly). -/
theorem tendsto_neg_sD_div_log :
    Tendsto (fun R => -Real.log (gD R) / Real.log R) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun R : ℝ => (1 / 4 * Real.log 2) / Real.log R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h2 : Tendsto (fun R : ℝ => 1 / 2 + (1 / 4 * Real.log 2) / Real.log R) atTop
      (𝓝 (1 / 2)) := by
    have := h1.const_add (1 / 2)
    rwa [add_zero] at this
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  have : 0 < Real.log R := Real.log_pos hR
  rw [sD_eq (by linarith)]
  field_simp
  ring

/-- "The first harmonic of the boundary potential at a Neumann boundary has dimension `1/R²`.
For `R > 1` it is relevant": `1/R² < 1`. -/
theorem first_harmonic_relevant {R : ℝ} (hR : 1 < R) : 1 / R ^ 2 < 1 := by
  rw [div_lt_one (by positivity)]
  nlinarith

/-! ### Fig. 1: slopes with respect to `log R` -/

/-- The termwise derivative of the theta series, `ϑ'(t) = -π ∑ᵥ (vᵀQv) e^{-π t vᵀQv}`. -/
noncomputable def thetaDeriv (t : ℝ) : ℝ :=
  ∑' v : ℤ × ℤ, -π * qform v * Real.exp (-π * t * qform v)

theorem pi_qform_mul_exp_le {a : ℝ} (ha : 0 < a) (v : ℤ × ℤ) :
    π * qform v * Real.exp (-π * a * qform v)
      ≤ 2 / a * Real.exp (-π * (a / 2) * qform v) := by
  have h1 : π * (a / 2) * qform v ≤ Real.exp (π * (a / 2) * qform v) := by
    have := Real.add_one_le_exp (π * (a / 2) * qform v)
    linarith
  have h2 : Real.exp (-π * a * qform v)
      = Real.exp (-π * (a / 2) * qform v) * Real.exp (-π * (a / 2) * qform v) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (π * (a / 2) * qform v) * Real.exp (-π * (a / 2) * qform v) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  have hE : 0 < Real.exp (-π * (a / 2) * qform v) := Real.exp_pos _
  calc π * qform v * Real.exp (-π * a * qform v)
      = 2 / a * ((π * (a / 2) * qform v) * Real.exp (-π * (a / 2) * qform v))
          * Real.exp (-π * (a / 2) * qform v) := by
        rw [h2]; field_simp
    _ ≤ 2 / a * (Real.exp (π * (a / 2) * qform v) * Real.exp (-π * (a / 2) * qform v))
          * Real.exp (-π * (a / 2) * qform v) := by
        gcongr
    _ = 2 / a * Real.exp (-π * (a / 2) * qform v) := by rw [h3, mul_one]

theorem summable_pi_qform_mul_exp {t : ℝ} (ht : 0 < t) :
    Summable (fun v : ℤ × ℤ => π * qform v * Real.exp (-π * t * qform v)) := by
  refine Summable.of_nonneg_of_le (fun v => ?_) (pi_qform_mul_exp_le ht)
    ((summable_theta (half_pos ht)).mul_left _)
  have := qform_nonneg v
  positivity

/-- `ϑ` is differentiable on `t > 0`, with derivative the termwise differentiated series. -/
theorem hasDerivAt_theta {t : ℝ} (ht : 0 < t) : HasDerivAt theta (thetaDeriv t) t := by
  have ha : 0 < t / 2 := by positivity
  have hu : Summable (fun v : ℤ × ℤ => 2 / (t / 2) * Real.exp (-π * (t / 2 / 2) * qform v)) :=
    (summable_theta (by positivity)).mul_left _
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (t / 2))
    (g := fun (v : ℤ × ℤ) (y : ℝ) => Real.exp (-π * y * qform v))
    (g' := fun (v : ℤ × ℤ) (y : ℝ) => -π * qform v * Real.exp (-π * y * qform v))
    (y₀ := t) (y := t) hu isOpen_Ioi isPreconnected_Ioi ?_ ?_ ?_ ?_ ?_
  · intro v y _
    have h1 : HasDerivAt (fun y : ℝ => -π * y * qform v) (-π * qform v) y := by
      have := ((hasDerivAt_id y).const_mul (-π)).mul_const (qform v)
      simpa using this
    have h2 := h1.exp
    convert h2 using 1
    ring
  · intro v y hy
    have hq := qform_nonneg v
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_nonneg hq, Real.abs_exp]
    refine le_trans ?_ (pi_qform_mul_exp_le ha v)
    have hy' : t / 2 ≤ y := le_of_lt hy
    have hexp : Real.exp (-π * y * qform v) ≤ Real.exp (-π * (t / 2) * qform v) := by
      apply Real.exp_le_exp.mpr
      have := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hy')) hq
      nlinarith
    have hpq : 0 ≤ π * qform v := mul_nonneg Real.pi_pos.le hq
    exact mul_le_mul_of_nonneg_left hexp hpq
  · exact Set.mem_Ioi.mpr (by linarith)
  · exact summable_theta ht
  · exact Set.mem_Ioi.mpr (by linarith)

/-- `|ϑ'(t)| ≤ 2 e^π ϑ(1/2) e^{-π t}` for `t ≥ 1`. -/
theorem abs_thetaDeriv_le {t : ℝ} (ht : 1 ≤ t) :
    |thetaDeriv t| ≤ 2 * Real.exp π * theta (1 / 2) * Real.exp (-π * t) := by
  have ht0 : 0 < t := by linarith
  have hneg : thetaDeriv t = -∑' v : ℤ × ℤ, π * qform v * Real.exp (-π * t * qform v) := by
    rw [thetaDeriv, ← tsum_neg]
    refine tsum_congr (fun v => ?_)
    ring
  have hnn : 0 ≤ ∑' v : ℤ × ℤ, π * qform v * Real.exp (-π * t * qform v) :=
    tsum_nonneg (fun v => by have := qform_nonneg v; positivity)
  rw [hneg, abs_neg, abs_of_nonneg hnn]
  have hle : ∀ v : ℤ × ℤ, π * qform v * Real.exp (-π * t * qform v)
      ≤ (2 * Real.exp (-π * (t - 1))) * Real.exp (-π * (1 / 2) * qform v) := by
    intro v
    by_cases hv : v = 0
    · subst hv
      simp only [qform_zero, mul_zero, zero_mul]
      positivity
    · have hq := one_le_qform hv
      have h1 := pi_qform_mul_exp_le one_pos v
      have h2 : Real.exp (-π * t * qform v)
          = Real.exp (-π * 1 * qform v) * Real.exp (-π * (t - 1) * qform v) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-π * (t - 1) * qform v) ≤ Real.exp (-π * (t - 1)) := by
        apply Real.exp_le_exp.mpr
        have := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr hq)
        nlinarith
      have h4 : 0 ≤ π * qform v * Real.exp (-π * 1 * qform v) := by positivity
      calc π * qform v * Real.exp (-π * t * qform v)
          = (π * qform v * Real.exp (-π * 1 * qform v)) * Real.exp (-π * (t - 1) * qform v) := by
            rw [h2]; ring
        _ ≤ (2 / 1 * Real.exp (-π * (1 / 2) * qform v)) * Real.exp (-π * (t - 1)) :=
            mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
        _ = (2 * Real.exp (-π * (t - 1))) * Real.exp (-π * (1 / 2) * qform v) := by ring
  have h5 := (summable_pi_qform_mul_exp ht0).tsum_le_tsum hle
    ((summable_theta (by norm_num : (0 : ℝ) < 1 / 2)).mul_left _)
  rw [tsum_mul_left] at h5
  have h6 : Real.exp (-π * (t - 1)) = Real.exp π * Real.exp (-π * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h7 : theta (1 / 2) = ∑' v : ℤ × ℤ, Real.exp (-π * (1 / 2) * qform v) := rfl
  rw [← h7, h6] at h5
  linarith

theorem tendsto_mul_thetaDeriv : Tendsto (fun t => t * thetaDeriv t) atTop (𝓝 0) := by
  set C : ℝ := 2 * Real.exp π * theta (1 / 2) with hC
  have hlim : Tendsto (fun t : ℝ => C / π * ((π * t) ^ 1 * Real.exp (-(π * t)))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop Real.pi_pos)
    have h2 := h1.const_mul (C / π)
    rw [mul_zero] at h2
    exact h2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  have h := abs_thetaDeriv_le ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
  have hpi := Real.pi_pos
  have : C / π * ((π * t) ^ 1 * Real.exp (-(π * t))) = t * (C * Real.exp (-π * t)) := by
    rw [neg_mul]; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left h ht0.le

/-- The derivative of `R ↦ I⁽³⁾(1/2)` at `R > 0`. -/
theorem hasDerivAt_I3 {R : ℝ} (hR : 0 < R) :
    HasDerivAt I3 ((1 + 2 * (R ^ 2 * thetaDeriv (R ^ 2)) / theta (R ^ 2)) / R) R := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hθ := theta_pos hR2
  have hθ1 := theta_pos one_pos
  have h1 : HasDerivAt (fun R : ℝ => R ^ 2) (2 * R) R := by
    simpa using hasDerivAt_pow 2 R
  have h2 : HasDerivAt (fun R : ℝ => theta (R ^ 2)) (thetaDeriv (R ^ 2) * (2 * R)) R :=
    HasDerivAt.comp (h₂ := theta) R (hasDerivAt_theta hR2) h1
  have h3 : HasDerivAt (fun R : ℝ => R * theta (R ^ 2))
      (1 * theta (R ^ 2) + R * (thetaDeriv (R ^ 2) * (2 * R))) R :=
    (hasDerivAt_id R).mul h2
  have h4 := h3.div_const (theta 1)
  have hne : R * theta (R ^ 2) / theta 1 ≠ 0 := by positivity
  have h5 : HasDerivAt I3
      ((1 * theta (R ^ 2) + R * (thetaDeriv (R ^ 2) * (2 * R))) / theta 1
        / (R * theta (R ^ 2) / theta 1)) R :=
    (h4.log hne).const_add (2 / 9 * Real.log 2)
  convert h5 using 1
  field_simp

/-- The logarithmic slope `R ∂_R I⁽³⁾(1/2) = 1 + 2R² ϑ'(R²)/ϑ(R²)`. -/
theorem mul_deriv_I3 {R : ℝ} (hR : 0 < R) :
    R * deriv I3 R = 1 + 2 * (R ^ 2 * thetaDeriv (R ^ 2)) / theta (R ^ 2) := by
  rw [(hasDerivAt_I3 hR).deriv]
  field_simp

/-- Fig. 1: "At large radius the slope [of `I⁽³⁾(1/2)`] with respect to `log R` approaches
one": `R ∂_R I⁽³⁾(1/2) → 1`. -/
theorem tendsto_slope_I3 : Tendsto (fun R => R * deriv I3 R) atTop (𝓝 1) := by
  have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have h1 : Tendsto (fun R : ℝ => R ^ 2 * thetaDeriv (R ^ 2)) atTop (𝓝 0) :=
    tendsto_mul_thetaDeriv.comp hsq
  have h2 : Tendsto (fun R : ℝ => theta (R ^ 2)) atTop (𝓝 1) := tendsto_theta_atTop.comp hsq
  have h3 : Tendsto (fun R : ℝ => 1 + 2 * (R ^ 2 * thetaDeriv (R ^ 2)) / theta (R ^ 2)) atTop
      (𝓝 (1 + 2 * 0 / 1)) :=
    ((h1.const_mul 2).div h2 one_ne_zero).const_add 1
  have h4 : (1 : ℝ) + 2 * 0 / 1 = 1 := by norm_num
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [mul_deriv_I3 hR]

theorem deriv_I3_exp (x : ℝ) :
    deriv (fun y => I3 (Real.exp y)) x = Real.exp x * deriv I3 (Real.exp x) := by
  have h := (hasDerivAt_I3 (Real.exp_pos x)).comp x (Real.hasDerivAt_exp x)
  rw [(hasDerivAt_I3 (Real.exp_pos x)).deriv]
  rw [mul_comm]
  exact h.deriv

/-- Fig. 1, literally: with `x = log R`, the slope `d I⁽³⁾(1/2) / dx` tends to one as
`x → ∞`. -/
theorem tendsto_deriv_I3_exp :
    Tendsto (fun x => deriv (fun y => I3 (Real.exp y)) x) atTop (𝓝 1) := by
  have := tendsto_slope_I3.comp Real.tendsto_exp_atTop
  refine this.congr (fun x => ?_)
  rw [deriv_I3_exp]
  rfl

/-- Fig. 1, literally: with `x = log R`, the slope `d(-s_D)/dx` equals one-half (for all
`x`, hence also in the limit). -/
theorem deriv_neg_sD_exp (x : ℝ) :
    deriv (fun y => -Real.log (gD (Real.exp y))) x = 1 / 2 := by
  have h : (fun y : ℝ => -Real.log (gD (Real.exp y)))
      = fun y : ℝ => 1 / 2 * y + 1 / 4 * Real.log 2 := by
    funext y
    rw [sD_eq (Real.exp_pos y), Real.log_exp]
    ring
  rw [h]
  have h1 : HasDerivAt (fun y : ℝ => 1 / 2 * y + 1 / 4 * Real.log 2) (1 / 2) x := by
    have := ((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).add_const (1 / 4 * Real.log 2)
    simpa using this
  exact h1.deriv

/-! ### Consequences for the form of the bound, Eq. (3) -/

/-- "Since `-s_D = (1/2) log R + O(1)`, the coefficient of `I⁽³⁾(1/2)` in Eq. (3) must be at
least `1/2`": if `s_D ≥ -α I⁽³⁾(1/2) - K` holds for all radii `R ≥ 1`, then `α ≥ 1/2`. -/
theorem coefficient_ge_half {α K : ℝ}
    (h : ∀ R ≥ 1, -α * I3 R - K ≤ Real.log (gD R)) : 1 / 2 ≤ α := by
  by_contra hα
  have hα' : 0 < 1 / 2 - α := by linarith [not_le.mp hα]
  have h1 : Tendsto (fun R : ℝ => (1 / 2 - α) * Real.log R) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hα'
  have h2 := (tendsto_I3_sub_log.const_mul (-α))
  have h3 := h1.atTop_add h2
  have h4 := (tendsto_atTop.mp h3 (K - 1 / 4 * Real.log 2 + 1)).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨R, hR1, hR2⟩ := h4.exists
  have hR0 : 0 < R := by linarith
  have h5 := h R hR2
  rw [sD_eq hR0] at h5
  linarith

/-- The constant `1/2` in `coefficient_ge_half` is optimal, and its hypothesis is satisfiable:
with coefficient exactly `1/2` (and `K = log 2`) the bound does hold for all `R ≥ 1`. -/
theorem coefficient_half_attained :
    ∃ K : ℝ, ∀ R ≥ 1, -(1 / 2 : ℝ) * I3 R - K ≤ Real.log (gD R) := by
  refine ⟨Real.log 2, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 := I3_ge_log hR0
  have h2 := log_theta_one_le
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [sD_eq hR0]
  linarith

/-- "At `R = 1`, `I⁽³⁾(1/2) = (2/9) log 2` and `-s_D = (1/4) log 2`, so a bound of this form
needs an additive correction of at least `(log 2)/36` at `c = 1`". -/
theorem additive_correction {K : ℝ} (h : -I3 1 - K ≤ Real.log (gD 1)) :
    Real.log 2 / 36 ≤ K := by
  rw [I3_one, sD_eq one_pos, Real.log_one] at h
  linarith

/-- Sharp form of `additive_correction`: at `R = 1` the bound `s_D ≥ -I⁽³⁾(1/2) - K` holds
exactly when `K ≥ (log 2)/36`. -/
theorem additive_correction_iff {K : ℝ} :
    -I3 1 - K ≤ Real.log (gD 1) ↔ Real.log 2 / 36 ≤ K := by
  rw [I3_one, sD_eq one_pos, Real.log_one]
  constructor <;> intro h <;> linarith

/-- Consistency of Eq. (3), `s_B ≥ -I⁽³⁾(1/2) - c`, with the exact Dirichlet boundary entropy
of the compact boson (`c = 1`) at every radius. -/
theorem main_bound_holds_dirichlet {R : ℝ} (hR : 0 < R) : -I3 R - 1 ≤ Real.log (gD R) := by
  have h1 := I3_ge_abs_log hR
  have h2 := log_theta_one_le
  have h3 := Real.log_two_lt_d9
  have h4 := Real.log_two_gt_d9
  have h5 := neg_abs_le (Real.log R)
  have h6 := le_abs_self (Real.log R)
  rw [sD_eq hR]
  linarith

/-- Consistency of Eq. (3), `s_B ≥ -I⁽³⁾(1/2) - c`, with the exact Neumann boundary entropy
of the compact boson (`c = 1`) at every radius. -/
theorem main_bound_holds_neumann {R : ℝ} (hR : 0 < R) : -I3 R - 1 ≤ Real.log (gN R) := by
  have h1 := I3_ge_abs_log hR
  have h2 := log_theta_one_le
  have h3 := Real.log_two_lt_d9
  have h4 := Real.log_two_gt_d9
  have h5 := neg_abs_le (Real.log R)
  have h6 := le_abs_self (Real.log R)
  rw [log_gN hR]
  linarith

/-- Product-theory remark: "The product theory has `c = 2`, and for `R ≥ √6` the first boson
has a scalar of dimension `1/(2R²) ≤ (c-1)/12`". -/
theorem product_theory_gap {R : ℝ} (hR : √6 ≤ R) : 1 / (2 * R ^ 2) ≤ ((2 : ℝ) - 1) / 12 := by
  have h6 : (0 : ℝ) < √6 := by positivity
  have hR2 : 6 ≤ R ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

end ImpurityBound.CompactBoson

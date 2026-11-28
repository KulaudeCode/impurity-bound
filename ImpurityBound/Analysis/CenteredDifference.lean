import Mathlib

/-!
# Centered differences: the displayed inequality of Sec. S5

This file formalizes the unnumbered displayed inequality of Sec. S5 ("Vanishing of the boundary
heat capacity") of the paper *Bulk Entanglement Bounds Quantum Impurity Entropy from Below*:

> A centered difference of step `h` gives
> `|v''(w)| ≤ (4/h²) sup_{|t-w|≤h} |v(t)| + (h/3) sup_{|t-w|≤h} |v'''(t)|`.

The proof is the textbook one.  Taylor's theorem with Lagrange remainder at `w`, evaluated at
`w + h` and at `w - h`, gives points `ξ₁ ∈ (w, w+h)` and `ξ₂ ∈ (w-h, w)` with

`v(w+h) + v(w-h) - 2 v(w) = h² v''(w) + (h³/6) (v'''(ξ₁) - v'''(ξ₂))`,

and the triangle inequality gives the claim.

## Main statements

* `ImpurityBound.centered_difference_bound` : the inequality of Sec. S5 for a function that is
  `C³` on the closed interval `[w-h, w+h]`; `A` bounds `|v|` on the closed interval and `B` bounds
  `|v'''|` on the open interval `(w-h, w+h)`.  All derivatives occurring in the statement are
  honest derivatives (`iteratedDeriv`) at interior points of the interval.
* `ImpurityBound.centered_difference_bound_of_subset` : the same for `v` of class `C³` on a set
  `U ⊇ [w-h, w+h]` (e.g. an open set, as in the applications).
* `ImpurityBound.centered_difference_bound_iSup` : the inequality literally as displayed in the
  paper, with the two suprema over `|t - w| ≤ h` (i.e. `t ∈ [w-h, w+h]`), for `v` of class `C³`
  on an open set containing the interval.
* `ImpurityBound.centered_difference_bound_deriv` (and `..._of_subset`) : the first-order analogue
  `|v'(w)| ≤ A/h + h B₂/2`, where `B₂` bounds `|v''|`.  It is not displayed in the paper; it is the
  standard estimate that controls the first derivatives when the uniform limit of the second
  derivatives `J_m''` is identified with `J''` in Sec. S5.

## The forms in which Sec. S5 applies the inequality

Sec. S5 applies the inequality to `v = J_{m+1} - J_m` and to `v = J_m - 2 s_B(0)`:

* `ImpurityBound.centered_difference_bound_sub` : for `v = f - g`, stated directly for
  `|f''(w) - g''(w)|` in terms of bounds on `|f - g|` and `|f''' - g'''|`.
* `ImpurityBound.centered_difference_bound_sub_const` : for `v - c` with a constant `c`
  (`A` bounds `|v - c|`; the derivatives are those of `v`).
* `ImpurityBound.centered_difference_bound_deriv_sub`,
  `ImpurityBound.centered_difference_bound_deriv_sub_const` : first-order analogues.

## Auxiliary statements (sharper forms)

* `ImpurityBound.exists_taylor_lagrange_iteratedDeriv` : Taylor–Lagrange in either direction with
  honest derivatives at the base point.
* `ImpurityBound.exists_centered_second_difference`,
  `ImpurityBound.exists_centered_first_difference` : the exact centered-difference identities.
* `ImpurityBound.abs_iteratedDeriv_two_sub_centered_difference_le` :
  `|v''(w) - (v(w+h) + v(w-h) - 2v(w))/h²| ≤ hB/3`.
* `ImpurityBound.abs_deriv_sub_centered_difference_le` :
  `|v'(w) - (v(w+h) - v(w-h))/(2h)| ≤ hB₂/2`.

Nothing is weakened with respect to the paper: `centered_difference_bound` is slightly stronger
than the displayed inequality (the bound on `v'''` is only needed on the open interval, and `v`
need only be `C³` on the closed interval), and `centered_difference_bound_iSup` is the displayed
inequality itself.
-/

open Set
open scoped Nat Interval ContDiff

namespace ImpurityBound

/-! ### Taylor's theorem with honest derivatives at the base point -/

/-- If `f` is `C^n` at `x₀`, the Taylor polynomial "within `s`" at `x₀` (for a set `s` with unique
derivatives containing `x₀`) is the usual Taylor polynomial built from honest derivatives. -/
theorem taylorWithinEval_eq_sum_iteratedDeriv {f : ℝ → ℝ} {n : ℕ} {s : Set ℝ} {x₀ : ℝ}
    (hs : UniqueDiffOn ℝ s) (hx₀ : x₀ ∈ s) (hf : ContDiffAt ℝ n f x₀) (x : ℝ) :
    taylorWithinEval f n s x₀ x =
      ∑ k ∈ Finset.range (n + 1), (x - x₀) ^ k / k ! * iteratedDeriv k f x₀ := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iteratedDerivWithin_eq_iteratedDeriv hs (hf.of_le (by exact_mod_cast hk')) hx₀, smul_eq_mul]
  ring

/-- **Taylor's theorem with Lagrange remainder**, in either direction (`x < x₀` or `x₀ < x`),
with honest derivatives: if `f` is `C^{n+1}` on the closed interval between `x₀` and `x` and
`C^n` at `x₀`, then for some `x'` strictly between `x₀` and `x`,
`f x = ∑_{k ≤ n} (x - x₀)^k / k! * f⁽ᵏ⁾(x₀) + f⁽ⁿ⁺¹⁾(x') (x - x₀)^{n+1} / (n+1)!`. -/
theorem exists_taylor_lagrange_iteratedDeriv {f : ℝ → ℝ} {x₀ x : ℝ} {n : ℕ} (hx : x₀ ≠ x)
    (hf : ContDiffOn ℝ (n + 1) f (uIcc x₀ x)) (hf₀ : ContDiffAt ℝ n f x₀) :
    ∃ x' ∈ uIoo x₀ x,
      f x = ∑ k ∈ Finset.range (n + 1), (x - x₀) ^ k / k ! * iteratedDeriv k f x₀
        + iteratedDeriv (n + 1) f x' * (x - x₀) ^ (n + 1) / (n + 1)! := by
  obtain ⟨x', hx', h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hf
  refine ⟨x', hx', ?_⟩
  rw [taylorWithinEval_eq_sum_iteratedDeriv (uniqueDiffOn_uIcc hx) left_mem_uIcc hf₀] at h
  linarith

/-! ### The second-order centered difference (Sec. S5) -/

/-- The exact second-order centered difference identity: for `v` of class `C³` on `[w-h, w+h]`
there are `ξ₁ ∈ (w, w+h)` and `ξ₂ ∈ (w-h, w)` with
`v(w+h) + v(w-h) - 2 v(w) = h² v''(w) + (h³/6) (v'''(ξ₁) - v'''(ξ₂))`. -/
theorem exists_centered_second_difference {v : ℝ → ℝ} {w h : ℝ} (hh : 0 < h)
    (hv : ContDiffOn ℝ 3 v (Icc (w - h) (w + h))) :
    ∃ ξ₁ ∈ Ioo w (w + h), ∃ ξ₂ ∈ Ioo (w - h) w,
      v (w + h) + v (w - h) - 2 * v w =
        h ^ 2 * iteratedDeriv 2 v w
          + h ^ 3 / 6 * (iteratedDeriv 3 v ξ₁ - iteratedDeriv 3 v ξ₂) := by
  have hw : ContDiffAt ℝ 3 v w :=
    hv.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hw2 : ContDiffAt ℝ (2 : ℕ) v w := hw.of_le (by norm_num)
  have h3 : ((2 : ℕ) : WithTop ℕ∞) + 1 = 3 := by norm_num
  have hR : ContDiffOn ℝ ((2 : ℕ) + 1) v (uIcc w (w + h)) := by
    rw [h3, uIcc_of_le (by linarith)]
    exact hv.mono (Icc_subset_Icc (by linarith) le_rfl)
  have hL : ContDiffOn ℝ ((2 : ℕ) + 1) v (uIcc w (w - h)) := by
    rw [h3, uIcc_of_ge (by linarith)]
    exact hv.mono (Icc_subset_Icc le_rfl (by linarith))
  obtain ⟨ξ₁, hξ₁, e₁⟩ :=
    exists_taylor_lagrange_iteratedDeriv (x₀ := w) (x := w + h) (by linarith) hR hw2
  obtain ⟨ξ₂, hξ₂, e₂⟩ :=
    exists_taylor_lagrange_iteratedDeriv (x₀ := w) (x := w - h) (by linarith) hL hw2
  rw [uIoo_of_lt (by linarith)] at hξ₁
  rw [uIoo_of_gt (by linarith)] at hξ₂
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    Nat.factorial] at e₁ e₂
  norm_num at e₁ e₂
  rw [e₁, e₂]
  ring

/-- Error estimate for the second-order centered difference quotient:
`|v''(w) - (v(w+h) + v(w-h) - 2 v(w)) / h²| ≤ h B / 3` if `|v'''| ≤ B` on `(w-h, w+h)`. -/
theorem abs_iteratedDeriv_two_sub_centered_difference_le {v : ℝ → ℝ} {w h B : ℝ} (hh : 0 < h)
    (hv : ContDiffOn ℝ 3 v (Icc (w - h) (w + h)))
    (hB : ∀ t ∈ Ioo (w - h) (w + h), |iteratedDeriv 3 v t| ≤ B) :
    |iteratedDeriv 2 v w - (v (w + h) + v (w - h) - 2 * v w) / h ^ 2| ≤ h * B / 3 := by
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, e⟩ := exists_centered_second_difference hh hv
  have h₁ := abs_le.mp (hB ξ₁ ⟨by linarith [hξ₁.1], hξ₁.2⟩)
  have h₂ := abs_le.mp (hB ξ₂ ⟨hξ₂.1, by linarith [hξ₂.2]⟩)
  have key : iteratedDeriv 2 v w - (v (w + h) + v (w - h) - 2 * v w) / h ^ 2
      = -(h / 6 * (iteratedDeriv 3 v ξ₁ - iteratedDeriv 3 v ξ₂)) := by
    rw [e]
    field_simp
    ring
  rw [key, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h / 6)]
  have hd : |iteratedDeriv 3 v ξ₁ - iteratedDeriv 3 v ξ₂| ≤ 2 * B :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

/-- The centered difference bound of Sec. S5 applied to `v - c` for a constant `c` (as in the
last step of Sec. S5, where `v = J_m - 2 s_B(0)`): `A` bounds `|v - c|` on `[w-h, w+h]`, while the
second and third derivatives are those of `v` itself.  The case `c = 0` is
`centered_difference_bound`. -/
theorem centered_difference_bound_sub_const {v : ℝ → ℝ} {w h A B : ℝ} (c : ℝ) (hh : 0 < h)
    (hv : ContDiffOn ℝ 3 v (Icc (w - h) (w + h)))
    (hA : ∀ t ∈ Icc (w - h) (w + h), |v t - c| ≤ A)
    (hB : ∀ t ∈ Ioo (w - h) (w + h), |iteratedDeriv 3 v t| ≤ B) :
    |iteratedDeriv 2 v w| ≤ 4 * A / h ^ 2 + h * B / 3 := by
  have hd := abs_le.mp (abs_iteratedDeriv_two_sub_centered_difference_le hh hv hB)
  have hp := abs_le.mp (hA (w + h) ⟨by linarith, le_rfl⟩)
  have hm := abs_le.mp (hA (w - h) ⟨le_rfl, by linarith⟩)
  have hc := abs_le.mp (hA w ⟨by linarith, by linarith⟩)
  have hh2 : (0 : ℝ) < h ^ 2 := by positivity
  have hq : |(v (w + h) + v (w - h) - 2 * v w) / h ^ 2| ≤ 4 * A / h ^ 2 := by
    rw [abs_div, abs_of_pos hh2]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hh2.le
  have hq' := abs_le.mp hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Centered difference bound (displayed inequality of Sec. S5).**
`|v''(w)| ≤ (4/h²) sup_{|t-w|≤h} |v| + (h/3) sup_{|t-w|≤h} |v'''|`.

Here `v` is `C³` on the closed interval `[w-h, w+h]`, `A` is any bound for `|v|` on the closed
interval and `B` any bound for `|v'''|` on the open interval (which is slightly weaker than the
hypothesis in the paper, where the supremum of `|v'''|` runs over the closed interval).  The
derivatives `iteratedDeriv 2 v w` and `iteratedDeriv 3 v t` are honest derivatives, taken at
interior points of the interval. -/
theorem centered_difference_bound {v : ℝ → ℝ} {w h A B : ℝ} (hh : 0 < h)
    (hv : ContDiffOn ℝ 3 v (Icc (w - h) (w + h)))
    (hA : ∀ t ∈ Icc (w - h) (w + h), |v t| ≤ A)
    (hB : ∀ t ∈ Ioo (w - h) (w + h), |iteratedDeriv 3 v t| ≤ B) :
    |iteratedDeriv 2 v w| ≤ 4 * A / h ^ 2 + h * B / 3 :=
  centered_difference_bound_sub_const 0 hh hv (fun t ht => by simpa using hA t ht) hB

/-- The centered difference bound of Sec. S5 for a function that is `C³` on a set `U` containing
`[w-h, w+h]` (in the applications `U` is open, e.g. `U = (0, ∞)`). -/
theorem centered_difference_bound_of_subset {v : ℝ → ℝ} {U : Set ℝ} {w h A B : ℝ} (hh : 0 < h)
    (hv : ContDiffOn ℝ 3 v U) (hsub : Icc (w - h) (w + h) ⊆ U)
    (hA : ∀ t ∈ Icc (w - h) (w + h), |v t| ≤ A)
    (hB : ∀ t ∈ Ioo (w - h) (w + h), |iteratedDeriv 3 v t| ≤ B) :
    |iteratedDeriv 2 v w| ≤ 4 * A / h ^ 2 + h * B / 3 :=
  centered_difference_bound hh (hv.mono hsub) hA hB

/-- The centered difference bound of Sec. S5 applied to a difference `v = f - g` (as in Sec. S5,
where `v = J_{m+1} - J_m`), stated directly in terms of `f` and `g`:
`|f''(w) - g''(w)| ≤ (4/h²) sup |f - g| + (h/3) sup |f''' - g'''|`. -/
theorem centered_difference_bound_sub {f g : ℝ → ℝ} {w h A B : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 3 f (Icc (w - h) (w + h))) (hg : ContDiffOn ℝ 3 g (Icc (w - h) (w + h)))
    (hA : ∀ t ∈ Icc (w - h) (w + h), |f t - g t| ≤ A)
    (hB : ∀ t ∈ Ioo (w - h) (w + h), |iteratedDeriv 3 f t - iteratedDeriv 3 g t| ≤ B) :
    |iteratedDeriv 2 f w - iteratedDeriv 2 g w| ≤ 4 * A / h ^ 2 + h * B / 3 := by
  have hat : ∀ t ∈ Ioo (w - h) (w + h), ContDiffAt ℝ 3 f t ∧ ContDiffAt ℝ 3 g t := fun t ht =>
    ⟨hf.contDiffAt (Icc_mem_nhds ht.1 ht.2), hg.contDiffAt (Icc_mem_nhds ht.1 ht.2)⟩
  have hw : w ∈ Ioo (w - h) (w + h) := ⟨by linarith, by linarith⟩
  have h2 : iteratedDeriv 2 (f - g) w = iteratedDeriv 2 f w - iteratedDeriv 2 g w :=
    iteratedDeriv_sub ((hat w hw).1.of_le (by norm_num)) ((hat w hw).2.of_le (by norm_num))
  rw [← h2]
  refine centered_difference_bound hh (hf.sub hg) hA fun t ht => ?_
  rw [iteratedDeriv_sub ((hat t ht).1.of_le (by norm_num)) ((hat t ht).2.of_le (by norm_num))]
  exact hB t ht

/-- A `C^n` function on an open set has a continuous honest `m`-th derivative there (`m ≤ n`). -/
theorem continuousOn_iteratedDeriv_of_isOpen {v : ℝ → ℝ} {U : Set ℝ} {n : WithTop ℕ∞} {m : ℕ}
    (hU : IsOpen U) (hv : ContDiffOn ℝ n v U) (hmn : (m : WithTop ℕ∞) ≤ n) :
    ContinuousOn (iteratedDeriv m v) U :=
  (hv.continuousOn_iteratedDerivWithin hmn hU.uniqueDiffOn).congr
    fun _ hx => (iteratedDerivWithin_of_isOpen hU hx).symm

/-- The index set of the suprema in `centered_difference_bound_iSup` is the set `|t - w| ≤ h` of
the paper. -/
theorem mem_Icc_sub_add_iff_abs_sub_le {w h t : ℝ} : t ∈ Icc (w - h) (w + h) ↔ |t - w| ≤ h := by
  rw [abs_le, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **The displayed inequality of Sec. S5, verbatim**:
`|v''(w)| ≤ (4/h²) sup_{|t-w|≤h} |v(t)| + (h/3) sup_{|t-w|≤h} |v'''(t)|`
for `v` of class `C³` on an open set containing `[w-h, w+h]`.  The suprema are over the compact
interval `[w-h, w+h] = {t | |t - w| ≤ h}` (see `mem_Icc_sub_add_iff_abs_sub_le`) and are suprema
of bounded sets, by continuity of `v` and `v'''`. -/
theorem centered_difference_bound_iSup {v : ℝ → ℝ} {U : Set ℝ} {w h : ℝ} (hh : 0 < h)
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hsub : Icc (w - h) (w + h) ⊆ U) :
    |iteratedDeriv 2 v w| ≤
      4 / h ^ 2 * (⨆ t : Icc (w - h) (w + h), |v t|)
        + h / 3 * (⨆ t : Icc (w - h) (w + h), |iteratedDeriv 3 v t|) := by
  have bdd : ∀ {f : ℝ → ℝ}, ContinuousOn f U →
      BddAbove (range fun t : Icc (w - h) (w + h) => |f t|) := by
    intro f hf
    have := isCompact_Icc.bddAbove_image (hf.mono hsub).abs
    rwa [image_eq_range] at this
  have hvc : ContinuousOn v U := hv.continuousOn
  have hv3 : ContinuousOn (iteratedDeriv 3 v) U :=
    continuousOn_iteratedDeriv_of_isOpen hU hv (by norm_num)
  have h := centered_difference_bound_of_subset hh hv hsub
    (A := ⨆ t : Icc (w - h) (w + h), |v t|)
    (B := ⨆ t : Icc (w - h) (w + h), |iteratedDeriv 3 v t|)
    (fun t ht => le_ciSup (bdd hvc) (⟨t, ht⟩ : Icc (w - h) (w + h)))
    (fun t ht => le_ciSup (bdd hv3) (⟨t, Ioo_subset_Icc_self ht⟩ : Icc (w - h) (w + h)))
  calc |iteratedDeriv 2 v w| ≤ _ := h
    _ = _ := by ring

/-! ### The first-order analogue -/

/-- The exact first-order centered difference identity: for `v` of class `C²` on `[w-h, w+h]`
there are `ξ₁ ∈ (w, w+h)` and `ξ₂ ∈ (w-h, w)` with
`v(w+h) - v(w-h) = 2 h v'(w) + (h²/2) (v''(ξ₁) - v''(ξ₂))`. -/
theorem exists_centered_first_difference {v : ℝ → ℝ} {w h : ℝ} (hh : 0 < h)
    (hv : ContDiffOn ℝ 2 v (Icc (w - h) (w + h))) :
    ∃ ξ₁ ∈ Ioo w (w + h), ∃ ξ₂ ∈ Ioo (w - h) w,
      v (w + h) - v (w - h) =
        2 * h * deriv v w + h ^ 2 / 2 * (iteratedDeriv 2 v ξ₁ - iteratedDeriv 2 v ξ₂) := by
  have hw : ContDiffAt ℝ 2 v w :=
    hv.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hw1 : ContDiffAt ℝ (1 : ℕ) v w := hw.of_le (by norm_num)
  have h2 : ((1 : ℕ) : WithTop ℕ∞) + 1 = 2 := by norm_num
  have hR : ContDiffOn ℝ ((1 : ℕ) + 1) v (uIcc w (w + h)) := by
    rw [h2, uIcc_of_le (by linarith)]
    exact hv.mono (Icc_subset_Icc (by linarith) le_rfl)
  have hL : ContDiffOn ℝ ((1 : ℕ) + 1) v (uIcc w (w - h)) := by
    rw [h2, uIcc_of_ge (by linarith)]
    exact hv.mono (Icc_subset_Icc le_rfl (by linarith))
  obtain ⟨ξ₁, hξ₁, e₁⟩ :=
    exists_taylor_lagrange_iteratedDeriv (x₀ := w) (x := w + h) (by linarith) hR hw1
  obtain ⟨ξ₂, hξ₂, e₂⟩ :=
    exists_taylor_lagrange_iteratedDeriv (x₀ := w) (x := w - h) (by linarith) hL hw1
  rw [uIoo_of_lt (by linarith)] at hξ₁
  rw [uIoo_of_gt (by linarith)] at hξ₂
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.factorial] at e₁ e₂
  norm_num at e₁ e₂
  rw [e₁, e₂]
  ring

/-- Error estimate for the first-order centered difference quotient:
`|v'(w) - (v(w+h) - v(w-h)) / (2h)| ≤ h B / 2` if `|v''| ≤ B` on `(w-h, w+h)`. -/
theorem abs_deriv_sub_centered_difference_le {v : ℝ → ℝ} {w h B : ℝ} (hh : 0 < h)
    (hv : ContDiffOn ℝ 2 v (Icc (w - h) (w + h)))
    (hB : ∀ t ∈ Ioo (w - h) (w + h), |iteratedDeriv 2 v t| ≤ B) :
    |deriv v w - (v (w + h) - v (w - h)) / (2 * h)| ≤ h * B / 2 := by
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, e⟩ := exists_centered_first_difference hh hv
  have h₁ := abs_le.mp (hB ξ₁ ⟨by linarith [hξ₁.1], hξ₁.2⟩)
  have h₂ := abs_le.mp (hB ξ₂ ⟨hξ₂.1, by linarith [hξ₂.2]⟩)
  have key : deriv v w - (v (w + h) - v (w - h)) / (2 * h)
      = -(h / 4 * (iteratedDeriv 2 v ξ₁ - iteratedDeriv 2 v ξ₂)) := by
    rw [e]
    field_simp
    ring
  rw [key, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h / 4)]
  have hd : |iteratedDeriv 2 v ξ₁ - iteratedDeriv 2 v ξ₂| ≤ 2 * B :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

/-- The first-order centered difference bound applied to `v - c` for a constant `c`: `A` bounds
`|v - c|` on `[w-h, w+h]`, the derivatives are those of `v`.  The case `c = 0` is
`centered_difference_bound_deriv`. -/
theorem centered_difference_bound_deriv_sub_const {v : ℝ → ℝ} {w h A B₂ : ℝ} (c : ℝ) (hh : 0 < h)
    (hv : ContDiffOn ℝ 2 v (Icc (w - h) (w + h)))
    (hA : ∀ t ∈ Icc (w - h) (w + h), |v t - c| ≤ A)
    (hB : ∀ t ∈ Ioo (w - h) (w + h), |iteratedDeriv 2 v t| ≤ B₂) :
    |deriv v w| ≤ A / h + h * B₂ / 2 := by
  have hd := abs_le.mp (abs_deriv_sub_centered_difference_le hh hv hB)
  have hp := abs_le.mp (hA (w + h) ⟨by linarith, le_rfl⟩)
  have hm := abs_le.mp (hA (w - h) ⟨le_rfl, by linarith⟩)
  have h2h : (0 : ℝ) < 2 * h := by positivity
  have hq : |(v (w + h) - v (w - h)) / (2 * h)| ≤ A / h := by
    rw [abs_div, abs_of_pos h2h, div_le_div_iff₀ h2h hh]
    have : |v (w + h) - v (w - h)| ≤ 2 * A := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hq' := abs_le.mp hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **First-order centered difference bound** (the analogue of `centered_difference_bound` one
order lower): `|v'(w)| ≤ A / h + h B₂ / 2`, where `v` is `C²` on `[w-h, w+h]`, `|v| ≤ A` on the
closed interval and `|v''| ≤ B₂` on the open interval. -/
theorem centered_difference_bound_deriv {v : ℝ → ℝ} {w h A B₂ : ℝ} (hh : 0 < h)
    (hv : ContDiffOn ℝ 2 v (Icc (w - h) (w + h)))
    (hA : ∀ t ∈ Icc (w - h) (w + h), |v t| ≤ A)
    (hB : ∀ t ∈ Ioo (w - h) (w + h), |iteratedDeriv 2 v t| ≤ B₂) :
    |deriv v w| ≤ A / h + h * B₂ / 2 :=
  centered_difference_bound_deriv_sub_const 0 hh hv (fun t ht => by simpa using hA t ht) hB

/-- The first-order centered difference bound for a function that is `C²` on a set `U` containing
`[w-h, w+h]`. -/
theorem centered_difference_bound_deriv_of_subset {v : ℝ → ℝ} {U : Set ℝ} {w h A B₂ : ℝ}
    (hh : 0 < h) (hv : ContDiffOn ℝ 2 v U) (hsub : Icc (w - h) (w + h) ⊆ U)
    (hA : ∀ t ∈ Icc (w - h) (w + h), |v t| ≤ A)
    (hB : ∀ t ∈ Ioo (w - h) (w + h), |iteratedDeriv 2 v t| ≤ B₂) :
    |deriv v w| ≤ A / h + h * B₂ / 2 :=
  centered_difference_bound_deriv hh (hv.mono hsub) hA hB

/-- The first-order centered difference bound applied to a difference `v = f - g`:
`|f'(w) - g'(w)| ≤ (1/h) sup |f - g| + (h/2) sup |f'' - g''|`. -/
theorem centered_difference_bound_deriv_sub {f g : ℝ → ℝ} {w h A B₂ : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 2 f (Icc (w - h) (w + h))) (hg : ContDiffOn ℝ 2 g (Icc (w - h) (w + h)))
    (hA : ∀ t ∈ Icc (w - h) (w + h), |f t - g t| ≤ A)
    (hB : ∀ t ∈ Ioo (w - h) (w + h), |iteratedDeriv 2 f t - iteratedDeriv 2 g t| ≤ B₂) :
    |deriv f w - deriv g w| ≤ A / h + h * B₂ / 2 := by
  have hat : ∀ t ∈ Ioo (w - h) (w + h), ContDiffAt ℝ 2 f t ∧ ContDiffAt ℝ 2 g t := fun t ht =>
    ⟨hf.contDiffAt (Icc_mem_nhds ht.1 ht.2), hg.contDiffAt (Icc_mem_nhds ht.1 ht.2)⟩
  have hw : w ∈ Ioo (w - h) (w + h) := ⟨by linarith, by linarith⟩
  have h1 : deriv (f - g) w = deriv f w - deriv g w :=
    deriv_sub ((hat w hw).1.differentiableAt (by norm_num))
      ((hat w hw).2.differentiableAt (by norm_num))
  rw [← h1]
  refine centered_difference_bound_deriv hh (hf.sub hg) hA fun t ht => ?_
  rw [iteratedDeriv_sub ((hat t ht).1.of_le (by norm_num)) ((hat t ht).2.of_le (by norm_num))]
  exact hB t ht

end ImpurityBound

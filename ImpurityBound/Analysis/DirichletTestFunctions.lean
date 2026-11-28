import Mathlib

/-!
# Dirichlet test functions: from the quantum energy inequality (11) to the pressure bound

This file formalizes the step of the paper *Bulk Entanglement Bounds Quantum Impurity Entropy from
Below* that turns the chiral quantum energy inequality, Eq. (11), into the pressure bound used in
Eq. (12).  The relevant text is Eq. (11) with the sentences following it (page 3), and the second
paragraph of Sec. S2 of the Supplemental Material (page 6):

> For a smooth real function `φ` supported in a null interval inside the strip, the chiral quantum
> energy inequality gives `∫ φ² ⟨T_ξξ⟩ dξ ≥ -(c/12π) ∫ (φ')² dξ`  (11).
> At fixed `η`, the coordinate `ξ = η - 2y` ranges over an interval of length `2L`.  For
> `∫ φ² = 1`, the infimum of `∫ (φ')²` is the lowest Dirichlet eigenvalue `π²/(2L)²`.  Summing the
> two chiral contributions gives `p ≥ -(2c/12π) (π/2L)² = -πc/(24L²)`.  The right-hand side is the
> ground-state Casimir pressure for identical conformal boundary conditions at the two ends.

> (Sec. S2) At fixed `η = t + y`, a segment of length `ℓ < 2L` in `ξ = t - y` lies in a causal
> diamond where the thermal state is locally normal on the bulk stress-tensor algebra.
> Equation (11) therefore applies to test functions supported there.  Smooth interior test
> functions approximate the first Dirichlet eigenfunction with convergent Dirichlet energy.
> Taking `ℓ → 2L` in the infimum `π²/ℓ²` gives the pressure estimate used in Eq. (12).

## What is assumed and what is proved

The quantum energy inequality itself is a physical input (P3 of the blueprint) and appears only as
a *hypothesis*: since each chiral component `⟨T_ξξ⟩ = τ` is constant ("by chirality and time
translation invariance"), Eq. (11) reads

`-(c / (12 π)) * ∫ (φ')² ≤ τ * ∫ φ²`

for every smooth `φ` supported in a segment of length `< 2L`.  (Both integrals are honest
Bochner integrals of integrable functions: `ImpurityBound.integrable_sq_of_tsupport_subset`,
`ImpurityBound.integrable_deriv_sq_of_tsupport_subset`.)  Everything else is proved:

* `ImpurityBound.exists_testFunction` (interface): for every `ℓ > 0` and `ε > 0` there is a smooth
  `φ` with `tsupport φ ⊆ [a, b] ⊆ (0, ℓ)`, `∫ φ² = 1` and `∫ (φ')² ≤ π²/ℓ² + ε`.
* `ImpurityBound.exists_testFunction_approx`: the same `φ` is moreover `L²`-close to the
  normalised first Dirichlet eigenfunction `√(2/ℓ) sin(πx/ℓ)` of `[0, ℓ]` ("smooth interior test
  functions approximate the first Dirichlet eigenfunction with convergent Dirichlet energy").
* `ImpurityBound.qei_lower_bound` (interface): if a constant `τ` satisfies (11) for all smooth
  test functions supported in a segment of length `< 2L`, then
  `τ ≥ -(c/(12π)) (π/(2L))² = -πc/(48L²)`.
  `ImpurityBound.qei_lower_bound_segment` is the version for a segment of arbitrary length `ℓ`
  (`τ ≥ -(c/(12π)) π²/ℓ²`, the bound before "taking `ℓ → 2L`"), and
  `ImpurityBound.qei_lower_bound_of_interior` only needs (11) for test functions supported in
  the open interval `(0, 2L)` (a weaker hypothesis; the interface form follows from it).
* `ImpurityBound.pressure_lower_bound`: "summing the two chiral contributions gives
  `p ≥ -πc/(24L²)`"; `ImpurityBound.casimir_pressure_eq` is the displayed equality
  `-(2c/(12π)) (π/(2L))² = -πc/(24L²)`, and `ImpurityBound.neg_deriv_casimir_energy` records
  that `-πc/(24L²)` is the pressure `-∂_L E₀` of the Casimir energy `E₀(L) = -πc/(24L)`.

The sentence "the infimum of `∫ (φ')²` is the lowest Dirichlet eigenvalue" also contains a lower
bound, which is not needed for the pressure estimate but is proved here as well:

* `ImpurityBound.sq_mul_integral_sq_le_integral_deriv_sq`,
  `ImpurityBound.dirichlet_eigenvalue_mul_integral_sq_le`: the Wirtinger–Poincaré inequality
  `π²/(b-a)² ∫ φ² ≤ ∫ (φ')²` for `C¹` functions supported in `[a, b]`.
* `ImpurityBound.isGLB_dirichlet_energy_interior`, `ImpurityBound.isGLB_dirichlet_energy`: over
  smooth `φ` with `∫ φ² = 1` supported inside `(0, ℓ)`, respectively in any segment of length
  `< ℓ`, the greatest lower bound of `∫ (φ')²` is exactly `π²/ℓ²`.
* `ImpurityBound.qei_iff`: consequently the hypothesis of `qei_lower_bound` is *equivalent* to
  its conclusion.  In particular the hypothesis is satisfiable (it is not vacuous), and
  `-πc/(48L²)` is the optimal consequence of (11) for a constant `τ`.

## Proof sketch

The approximants are `φ_δ(x) = sin(πx/ℓ) χ((x-δ)/δ) χ((ℓ-δ-x)/δ)` with
`χ = Real.smoothTransition` (namespace `ImpurityBound.DirichletTestFunctions`).  They vanish
outside `[δ, ℓ-δ]` and coincide with `sin(πx/ℓ)` on `[2δ, ℓ-2δ]`.  In the two cut-off regions
`|sin(πx/ℓ)| ≤ 2πδ/ℓ` while `|χ'| ≤ M`, so `|φ_δ'| ≤ (π/ℓ)(1 + 4M)` there, and the cut-off
regions contribute `O(δ)` to the Dirichlet energy:
`∫ φ_δ'² ≤ π²/(2ℓ) + 2δ ((π/ℓ)(1+4M))²` and `∫ φ_δ² ≥ ℓ/2 - 4δ`.  Normalising and letting
`δ → 0` gives `exists_testFunction`.  The reverse inequality uses the ground-state substitution
`φ'² - k²φ² = (φ' - kφ cot)² + (kφ² cot)'` with `cot = cot(k(x - x₀))`.

## Remarks on faithfulness

* The interface statements `exists_testFunction` and `qei_lower_bound` are exactly those of the
  blueprint; nothing is weakened with respect to the paper.
* In `qei_lower_bound` the inequality (11) is assumed for test functions supported in *any*
  segment `[a, b]` of length `b - a < 2L` of the real line, whereas the null segment across the
  strip is one fixed interval of length `2L`.  Since `τ` is constant, both sides of (11) are
  translation invariant, so this is the same assumption; in fact `qei_lower_bound_of_interior`
  derives the conclusion from (11) for test functions supported inside `(0, 2L)` only, and by
  `qei_iff` the conclusion gives (11) back on all segments of length `< 2L`.
* The Casimir energy `E₀(L) = -πc/(24L)` in `neg_deriv_casimir_energy` is the standard value for
  identical conformal boundary conditions; it is quoted, not derived (the paper only remarks that
  the right-hand side of the pressure bound is the ground-state Casimir pressure).
-/

namespace ImpurityBound

open Real MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ### The cut-off eigenfunctions -/

namespace DirichletTestFunctions

/-- The derivative of the smooth step `Real.smoothTransition` is bounded. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |deriv Real.smoothTransition x| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hzero : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition x = 0 := by
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.deriv_eq]; simp
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq]; simp
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [hzero x hx]; simp

/-- The cut-off function: `0` outside `(δ, ℓ - δ)` and `1` on `[2δ, ℓ - 2δ]`. -/
noncomputable def cutoff (ℓ δ x : ℝ) : ℝ :=
  Real.smoothTransition ((x - δ) / δ) * Real.smoothTransition ((ℓ - δ - x) / δ)

/-- The trial function: the first Dirichlet eigenfunction `sin (π x / ℓ)` of `[0, ℓ]`, cut off
smoothly near the two end points. -/
noncomputable def trial (ℓ δ x : ℝ) : ℝ := Real.sin (π * x / ℓ) * cutoff ℓ δ x

/-- The cut-off takes values in `[0, 1]`. -/
theorem cutoff_nonneg (ℓ δ x : ℝ) : 0 ≤ cutoff ℓ δ x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The cut-off takes values in `[0, 1]`. -/
theorem cutoff_le_one (ℓ δ x : ℝ) : cutoff ℓ δ x ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The cut-off vanishes on `(-∞, δ]`. -/
theorem cutoff_eq_zero_of_le {ℓ δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ δ) : cutoff ℓ δ x = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

/-- The cut-off vanishes on `[ℓ - δ, ∞)`. -/
theorem cutoff_eq_zero_of_ge {ℓ δ x : ℝ} (hδ : 0 < δ) (hx : ℓ - δ ≤ x) : cutoff ℓ δ x = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos (x := (ℓ - δ - x) / δ), mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

/-- The cut-off equals `1` on `[2δ, ℓ - 2δ]`. -/
theorem cutoff_eq_one {ℓ δ x : ℝ} (hδ : 0 < δ) (h1 : 2 * δ ≤ x) (h2 : x ≤ ℓ - 2 * δ) :
    cutoff ℓ δ x = 1 := by
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · rw [le_div_iff₀ hδ]; linarith
  · rw [le_div_iff₀ hδ]; linarith

/-- The cut-off is smooth. -/
theorem contDiff_cutoff (ℓ δ : ℝ) : ContDiff ℝ ∞ (cutoff ℓ δ) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  show ContDiff ℝ ∞ fun x =>
    Real.smoothTransition ((x - δ) / δ) * Real.smoothTransition ((ℓ - δ - x) / δ)
  exact (h.comp (by fun_prop)).mul (h.comp (by fun_prop))

/-- The trial function is smooth. -/
theorem contDiff_trial (ℓ δ : ℝ) : ContDiff ℝ ∞ (trial ℓ δ) := by
  show ContDiff ℝ ∞ fun x => Real.sin (π * x / ℓ) * cutoff ℓ δ x
  exact (Real.contDiff_sin.comp (by fun_prop)).mul (contDiff_cutoff ℓ δ)

/-- The derivative of the cut-off (chain and product rules). -/
theorem hasDerivAt_cutoff (ℓ δ x : ℝ) :
    HasDerivAt (cutoff ℓ δ)
      (deriv Real.smoothTransition ((x - δ) / δ) * (1 / δ) *
          Real.smoothTransition ((ℓ - δ - x) / δ) +
        Real.smoothTransition ((x - δ) / δ) *
          (deriv Real.smoothTransition ((ℓ - δ - x) / δ) * (-1 / δ))) x := by
  have hχ : ∀ y, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y := fun y =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable
      one_ne_zero).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ => (x - δ) / δ) (1 / δ) x := by
    simpa using ((hasDerivAt_id x).sub_const δ).div_const δ
  have h2 : HasDerivAt (fun x : ℝ => (ℓ - δ - x) / δ) (-1 / δ) x := by
    simpa using ((hasDerivAt_id x).const_sub (ℓ - δ)).div_const δ
  exact ((hχ _).comp x h1).mul ((hχ _).comp x h2)

/-- If `|χ'| ≤ M` then the derivative of the cut-off is bounded by `2M/δ`. -/
theorem abs_deriv_cutoff_le {ℓ δ M : ℝ} (hδ : 0 < δ)
    (hM : ∀ y, |deriv Real.smoothTransition y| ≤ M) (x : ℝ) :
    |deriv (cutoff ℓ δ) x| ≤ 2 * M / δ := by
  rw [(hasDerivAt_cutoff ℓ δ x).deriv]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have e1 : |deriv Real.smoothTransition ((x - δ) / δ) * (1 / δ) *
      Real.smoothTransition ((ℓ - δ - x) / δ)| ≤ M / δ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_pos (one_div_pos.2 hδ)]
    calc |deriv Real.smoothTransition ((x - δ) / δ)| * (1 / δ) *
          Real.smoothTransition ((ℓ - δ - x) / δ)
        ≤ M * (1 / δ) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hM _) (one_div_pos.2 hδ).le)
            (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
            (mul_nonneg hM0 (one_div_pos.2 hδ).le)
      _ = M / δ := by ring
  have e2 : |Real.smoothTransition ((x - δ) / δ) *
      (deriv Real.smoothTransition ((ℓ - δ - x) / δ) * (-1 / δ))| ≤ M / δ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), neg_div, abs_neg,
      abs_of_pos (one_div_pos.2 hδ)]
    calc Real.smoothTransition ((x - δ) / δ) *
          (|deriv Real.smoothTransition ((ℓ - δ - x) / δ)| * (1 / δ))
        ≤ 1 * (M * (1 / δ)) :=
          mul_le_mul (Real.smoothTransition.le_one _)
            (mul_le_mul_of_nonneg_right (hM _) (one_div_pos.2 hδ).le)
            (mul_nonneg (abs_nonneg _) (one_div_pos.2 hδ).le) zero_le_one
      _ = M / δ := by ring
  calc _ ≤ M / δ + M / δ := (abs_add_le _ _).trans (add_le_add e1 e2)
    _ = 2 * M / δ := by ring


/-- The trial function vanishes outside `[δ, ℓ - δ]`. -/
theorem trial_eq_zero_of_notMem {ℓ δ x : ℝ} (hδ : 0 < δ) (hx : x ∉ Icc δ (ℓ - δ)) :
    trial ℓ δ x = 0 := by
  unfold trial
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · rw [cutoff_eq_zero_of_le hδ hx.le, mul_zero]
  · rw [cutoff_eq_zero_of_ge hδ hx.le, mul_zero]

/-- The trial function coincides with the eigenfunction `sin (π x / ℓ)` on `[2δ, ℓ - 2δ]`. -/
theorem trial_eq_sin {ℓ δ x : ℝ} (hδ : 0 < δ) (h1 : 2 * δ ≤ x) (h2 : x ≤ ℓ - 2 * δ) :
    trial ℓ δ x = Real.sin (π * x / ℓ) := by
  unfold trial
  rw [cutoff_eq_one hδ h1 h2, mul_one]

/-- The trial function is bounded by `1`. -/
theorem trial_sq_le_one (ℓ δ x : ℝ) : trial ℓ δ x ^ 2 ≤ 1 := by
  unfold trial
  rw [mul_pow]
  have h1 : Real.sin (π * x / ℓ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have h2 : cutoff ℓ δ x ^ 2 ≤ 1 := pow_le_one₀ (cutoff_nonneg _ _ _) (cutoff_le_one _ _ _)
  calc Real.sin (π * x / ℓ) ^ 2 * cutoff ℓ δ x ^ 2 ≤ 1 * 1 :=
        mul_le_mul h1 h2 (sq_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The trial function is supported in `[δ, ℓ - δ]`. -/
theorem tsupport_trial_subset {ℓ δ : ℝ} (hδ : 0 < δ) : tsupport (trial ℓ δ) ⊆ Icc δ (ℓ - δ) :=
  closure_minimal (fun _ hx => by_contra fun h => hx (trial_eq_zero_of_notMem hδ h)) isClosed_Icc

/-- The trial function has compact support. -/
theorem hasCompactSupport_trial {ℓ δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (trial ℓ δ) :=
  HasCompactSupport.intro isCompact_Icc fun _ hx => trial_eq_zero_of_notMem hδ hx

/-- The derivative of the trial function vanishes outside `[δ, ℓ - δ]`. -/
theorem deriv_trial_eq_zero_of_notMem {ℓ δ x : ℝ} (hδ : 0 < δ) (hx : x ∉ Icc δ (ℓ - δ)) :
    deriv (trial ℓ δ) x = 0 := by
  by_contra h
  exact hx (tsupport_trial_subset hδ (support_deriv_subset h))

/-- The derivative of the eigenfunction `sin (π x / ℓ)`. -/
theorem hasDerivAt_sin_scaled (ℓ x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin (π * x / ℓ)) (π / ℓ * Real.cos (π * x / ℓ)) x := by
  have h1 : HasDerivAt (fun x : ℝ => π * x / ℓ) (π / ℓ) x := by
    simpa using ((hasDerivAt_id x).const_mul π).div_const ℓ
  have h2 := (Real.hasDerivAt_sin (π * x / ℓ)).comp x h1
  rw [mul_comm] at h2
  exact h2

/-- Product rule for the trial function. -/
theorem deriv_trial (ℓ δ x : ℝ) :
    deriv (trial ℓ δ) x =
      π / ℓ * Real.cos (π * x / ℓ) * cutoff ℓ δ x +
        Real.sin (π * x / ℓ) * deriv (cutoff ℓ δ) x := by
  have hc : HasDerivAt (cutoff ℓ δ) (deriv (cutoff ℓ δ) x) x :=
    ((contDiff_cutoff ℓ δ).differentiable (by simp)).differentiableAt.hasDerivAt
  exact ((hasDerivAt_sin_scaled ℓ x).mul hc).deriv

/-- In the interior region `(2δ, ℓ - 2δ)` the derivative of the trial function is that of the
eigenfunction. -/
theorem deriv_trial_eq_of_mem {ℓ δ x : ℝ} (hδ : 0 < δ) (h1 : 2 * δ < x) (h2 : x < ℓ - 2 * δ) :
    deriv (trial ℓ δ) x = π / ℓ * Real.cos (π * x / ℓ) := by
  have h : trial ℓ δ =ᶠ[𝓝 x] fun x => Real.sin (π * x / ℓ) := by
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    exact trial_eq_sin hδ hy.1.le hy.2.le
  rw [h.deriv_eq, (hasDerivAt_sin_scaled ℓ x).deriv]

/-- Global bound on the derivative of the trial function: the cut-off contributes
`|sin (π x / ℓ)| · 2M/δ`. -/
theorem abs_deriv_trial_le {ℓ δ M : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hM : ∀ y, |deriv Real.smoothTransition y| ≤ M) (x : ℝ) :
    |deriv (trial ℓ δ) x| ≤ π / ℓ + |Real.sin (π * x / ℓ)| * (2 * M / δ) := by
  rw [deriv_trial]
  have hπℓ : 0 < π / ℓ := div_pos Real.pi_pos hℓ
  have e1 : |π / ℓ * Real.cos (π * x / ℓ) * cutoff ℓ δ x| ≤ π / ℓ := by
    rw [abs_mul, abs_mul, abs_of_pos hπℓ, abs_of_nonneg (cutoff_nonneg _ _ _)]
    calc π / ℓ * |Real.cos (π * x / ℓ)| * cutoff ℓ δ x ≤ π / ℓ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hπℓ.le)
            (cutoff_le_one _ _ _) (cutoff_nonneg _ _ _) (by positivity)
      _ = π / ℓ := by ring
  have e2 : |Real.sin (π * x / ℓ) * deriv (cutoff ℓ δ) x| ≤
      |Real.sin (π * x / ℓ)| * (2 * M / δ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_deriv_cutoff_le hδ hM x) (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add e1 e2)

/-- In the left cut-off region the eigenfunction is `O(δ)`. -/
theorem abs_sin_le_of_mem_left {ℓ δ x : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) (hx : x ∈ Icc δ (2 * δ)) :
    |Real.sin (π * x / ℓ)| ≤ 2 * π * δ / ℓ := by
  have hx0 : 0 ≤ x := hδ.le.trans hx.1
  calc |Real.sin (π * x / ℓ)| ≤ |π * x / ℓ| := Real.abs_sin_le_abs
    _ = π * x / ℓ := abs_of_nonneg (by positivity)
    _ ≤ π * (2 * δ) / ℓ := by gcongr; exact hx.2
    _ = 2 * π * δ / ℓ := by ring

/-- In the right cut-off region the eigenfunction is `O(δ)`. -/
theorem abs_sin_le_of_mem_right {ℓ δ x : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hx : x ∈ Icc (ℓ - 2 * δ) (ℓ - δ)) :
    |Real.sin (π * x / ℓ)| ≤ 2 * π * δ / ℓ := by
  have hx0 : 0 ≤ ℓ - x := by linarith [hx.2]
  have hrw : Real.sin (π * x / ℓ) = Real.sin (π * (ℓ - x) / ℓ) := by
    rw [← Real.sin_pi_sub]
    congr 1
    field_simp
  rw [hrw]
  calc |Real.sin (π * (ℓ - x) / ℓ)| ≤ |π * (ℓ - x) / ℓ| := Real.abs_sin_le_abs
    _ = π * (ℓ - x) / ℓ := abs_of_nonneg (by positivity)
    _ ≤ π * (2 * δ) / ℓ := by gcongr; linarith [hx.1]
    _ = 2 * π * δ / ℓ := by ring

/-- In the two cut-off regions the derivative of the trial function is bounded uniformly in
`δ`: the factor `1/δ` from the cut-off is compensated by `|sin (π x / ℓ)| ≤ 2πδ/ℓ`. -/
theorem abs_deriv_trial_le_of_mem {ℓ δ M x : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hM : ∀ y, |deriv Real.smoothTransition y| ≤ M)
    (hx : x ∈ Icc δ (2 * δ) ∨ x ∈ Icc (ℓ - 2 * δ) (ℓ - δ)) :
    |deriv (trial ℓ δ) x| ≤ π / ℓ * (1 + 4 * M) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hs : |Real.sin (π * x / ℓ)| ≤ 2 * π * δ / ℓ := by
    rcases hx with hx | hx
    · exact abs_sin_le_of_mem_left hℓ hδ hx
    · exact abs_sin_le_of_mem_right hℓ hδ hx
  calc |deriv (trial ℓ δ) x| ≤ π / ℓ + |Real.sin (π * x / ℓ)| * (2 * M / δ) :=
        abs_deriv_trial_le hℓ hδ hM x
    _ ≤ π / ℓ + 2 * π * δ / ℓ * (2 * M / δ) := by gcongr
    _ = π / ℓ * (1 + 4 * M) := by field_simp; ring


/-- `∫₀^ℓ sin² (π x / ℓ) dx = ℓ/2`. -/
theorem integral_sin_sq_scaled {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x in (0 : ℝ)..ℓ, Real.sin (π * x / ℓ) ^ 2 = ℓ / 2 := by
  have hc : π / ℓ ≠ 0 := (div_pos Real.pi_pos hℓ).ne'
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := ℓ)
    (fun x => Real.sin x ^ 2) hc
  have e : (fun x : ℝ => Real.sin (π * x / ℓ) ^ 2) = fun x => Real.sin (π / ℓ * x) ^ 2 := by
    funext x; congr 2; ring
  have e2 : π / ℓ * ℓ = π := by field_simp
  rw [e, h, integral_sin_sq, e2]
  simp
  field_simp

/-- The Dirichlet energy of the eigenfunction: `∫₀^ℓ ((π/ℓ) cos (π x / ℓ))² dx = π²/(2ℓ)`. -/
theorem integral_cos_sq_scaled {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x in (0 : ℝ)..ℓ, (π / ℓ * Real.cos (π * x / ℓ)) ^ 2 = π ^ 2 / (2 * ℓ) := by
  have hc : π / ℓ ≠ 0 := (div_pos Real.pi_pos hℓ).ne'
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := ℓ)
    (fun x => Real.cos x ^ 2) hc
  have e : (fun x : ℝ => (π / ℓ * Real.cos (π * x / ℓ)) ^ 2) =
      fun x => (π / ℓ) ^ 2 * Real.cos (π / ℓ * x) ^ 2 := by
    funext x; rw [mul_pow]; congr 3; ring
  have e2 : π / ℓ * ℓ = π := by field_simp
  rw [e, intervalIntegral.integral_const_mul, h, integral_cos_sq, e2]
  simp
  field_simp

/-- Pointwise lower bound for the square of the trial function. -/
theorem trial_sq_ge {ℓ δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (Icc 0 ℓ).indicator (fun x => Real.sin (π * x / ℓ) ^ 2) x
        - (Icc 0 (2 * δ)).indicator (fun _ => (1 : ℝ)) x
        - (Icc (ℓ - 2 * δ) ℓ).indicator (fun _ => (1 : ℝ)) x ≤ trial ℓ δ x ^ 2 := by
  have hs1 : Real.sin (π * x / ℓ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have ht : 0 ≤ trial ℓ δ x ^ 2 := sq_nonneg _
  have hA : 0 ≤ (Icc 0 (2 * δ)).indicator (fun _ => (1 : ℝ)) x :=
    indicator_nonneg (fun _ _ => zero_le_one) x
  have hB : 0 ≤ (Icc (ℓ - 2 * δ) ℓ).indicator (fun _ => (1 : ℝ)) x :=
    indicator_nonneg (fun _ _ => zero_le_one) x
  by_cases hx : x ∈ Icc 0 ℓ
  · rw [indicator_of_mem hx]
    by_cases h1 : x < 2 * δ
    · have e : (Icc 0 (2 * δ)).indicator (fun _ => (1 : ℝ)) x = 1 :=
        indicator_of_mem (show x ∈ Icc 0 (2 * δ) from ⟨hx.1, h1.le⟩) _
      rw [e]
      linarith
    · by_cases h2 : ℓ - 2 * δ < x
      · have e : (Icc (ℓ - 2 * δ) ℓ).indicator (fun _ => (1 : ℝ)) x = 1 :=
          indicator_of_mem (show x ∈ Icc (ℓ - 2 * δ) ℓ from ⟨h2.le, hx.2⟩) _
        rw [e]
        linarith
      · rw [trial_eq_sin hδ (not_lt.1 h1) (not_lt.1 h2)]
        linarith
  · rw [indicator_of_notMem hx]
    linarith

/-- The square of the trial function is integrable. -/
theorem integrable_trial_sq {ℓ δ : ℝ} (hδ : 0 < δ) : Integrable fun x => trial ℓ δ x ^ 2 := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (contDiff_trial ℓ δ).continuous.pow 2
  · exact HasCompactSupport.intro (K := Icc δ (ℓ - δ)) isCompact_Icc fun x hx => by
      rw [trial_eq_zero_of_notMem hδ hx]; simp

/-- The `L²` norm of the trial function: `∫ φ_δ² ≥ ℓ/2 - 4δ`. -/
theorem integral_trial_sq_ge {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) :
    ℓ / 2 - 4 * δ ≤ ∫ x, trial ℓ δ x ^ 2 := by
  have hI1 : Integrable ((Icc 0 ℓ).indicator fun x => Real.sin (π * x / ℓ) ^ 2) :=
    (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
  have hI2 : Integrable ((Icc 0 (2 * δ)).indicator fun _ => (1 : ℝ)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hI3 : Integrable ((Icc (ℓ - 2 * δ) ℓ).indicator fun _ => (1 : ℝ)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have key : ∫ x, ((Icc 0 ℓ).indicator (fun x => Real.sin (π * x / ℓ) ^ 2) x
      - (Icc 0 (2 * δ)).indicator (fun _ => (1 : ℝ)) x
      - (Icc (ℓ - 2 * δ) ℓ).indicator (fun _ => (1 : ℝ)) x) ≤ ∫ x, trial ℓ δ x ^ 2 :=
    integral_mono ((hI1.sub hI2).sub hI3) (integrable_trial_sq hδ) fun x => trial_sq_ge hδ x
  have e1 := integral_sub (hI1.sub hI2) hI3
  have e2 := integral_sub hI1 hI2
  simp only [Pi.sub_apply] at e1 e2
  rw [e1, e2, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hℓ.le,
    integral_sin_sq_scaled hℓ, integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith)] at key
  simp only [smul_eq_mul, mul_one] at key
  linarith

/-- Pointwise upper bound for the square of the derivative of the trial function. -/
theorem sq_deriv_trial_le {ℓ δ M : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hM : ∀ y, |deriv Real.smoothTransition y| ≤ M) (x : ℝ) :
    deriv (trial ℓ δ) x ^ 2 ≤
      (Icc 0 ℓ).indicator (fun x => (π / ℓ * Real.cos (π * x / ℓ)) ^ 2) x
        + (Icc δ (2 * δ)).indicator (fun _ => (π / ℓ * (1 + 4 * M)) ^ 2) x
        + (Icc (ℓ - 2 * δ) (ℓ - δ)).indicator (fun _ => (π / ℓ * (1 + 4 * M)) ^ 2) x := by
  have hA : 0 ≤ (Icc 0 ℓ).indicator (fun x => (π / ℓ * Real.cos (π * x / ℓ)) ^ 2) x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) x
  have hB : 0 ≤ (Icc δ (2 * δ)).indicator (fun _ => (π / ℓ * (1 + 4 * M)) ^ 2) x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) x
  have hC : 0 ≤ (Icc (ℓ - 2 * δ) (ℓ - δ)).indicator (fun _ => (π / ℓ * (1 + 4 * M)) ^ 2) x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) x
  have hsq : ∀ h : x ∈ Icc δ (2 * δ) ∨ x ∈ Icc (ℓ - 2 * δ) (ℓ - δ),
      deriv (trial ℓ δ) x ^ 2 ≤ (π / ℓ * (1 + 4 * M)) ^ 2 := fun h => by
    rw [← sq_abs (deriv (trial ℓ δ) x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_trial_le_of_mem hℓ hδ hM h) 2
  by_cases h1 : x ∈ Icc δ (2 * δ)
  · have e : (Icc δ (2 * δ)).indicator (fun _ => (π / ℓ * (1 + 4 * M)) ^ 2) x =
        (π / ℓ * (1 + 4 * M)) ^ 2 := indicator_of_mem h1 _
    rw [e]
    linarith [hsq (Or.inl h1)]
  by_cases h2 : x ∈ Icc (ℓ - 2 * δ) (ℓ - δ)
  · have e : (Icc (ℓ - 2 * δ) (ℓ - δ)).indicator (fun _ => (π / ℓ * (1 + 4 * M)) ^ 2) x =
        (π / ℓ * (1 + 4 * M)) ^ 2 := indicator_of_mem h2 _
    rw [e]
    linarith [hsq (Or.inr h2)]
  by_cases h3 : x ∈ Icc δ (ℓ - δ)
  · have h4 : 2 * δ < x := by
      by_contra h; exact h1 ⟨h3.1, not_lt.1 h⟩
    have h5 : x < ℓ - 2 * δ := by
      by_contra h; exact h2 ⟨not_lt.1 h, h3.2⟩
    have e : (Icc 0 ℓ).indicator (fun x => (π / ℓ * Real.cos (π * x / ℓ)) ^ 2) x =
        (π / ℓ * Real.cos (π * x / ℓ)) ^ 2 :=
      indicator_of_mem (show x ∈ Icc 0 ℓ from ⟨by linarith, by linarith⟩) _
    rw [deriv_trial_eq_of_mem hδ h4 h5, e]
    linarith
  · rw [deriv_trial_eq_zero_of_notMem hδ h3]
    have : (0 : ℝ) ^ 2 = 0 := by norm_num
    linarith

/-- The Dirichlet energy of the trial function: `∫ φ_δ'² ≤ π²/(2ℓ) + 2δ ((π/ℓ)(1 + 4M))²`; the
cut-off regions contribute `O(δ)`. -/
theorem integral_deriv_trial_sq_le {ℓ δ M : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hM : ∀ y, |deriv Real.smoothTransition y| ≤ M) :
    ∫ x, deriv (trial ℓ δ) x ^ 2 ≤ π ^ 2 / (2 * ℓ) + 2 * δ * (π / ℓ * (1 + 4 * M)) ^ 2 := by
  have hI1 : Integrable ((Icc 0 ℓ).indicator fun x => (π / ℓ * Real.cos (π * x / ℓ)) ^ 2) :=
    (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
  have hI2 : Integrable ((Icc δ (2 * δ)).indicator fun _ => (π / ℓ * (1 + 4 * M)) ^ 2) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hI3 : Integrable
      ((Icc (ℓ - 2 * δ) (ℓ - δ)).indicator fun _ => (π / ℓ * (1 + 4 * M)) ^ 2) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have key : ∫ x, deriv (trial ℓ δ) x ^ 2 ≤
      ∫ x, ((Icc 0 ℓ).indicator (fun x => (π / ℓ * Real.cos (π * x / ℓ)) ^ 2) x
        + (Icc δ (2 * δ)).indicator (fun _ => (π / ℓ * (1 + 4 * M)) ^ 2) x
        + (Icc (ℓ - 2 * δ) (ℓ - δ)).indicator (fun _ => (π / ℓ * (1 + 4 * M)) ^ 2) x) :=
    integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) ((hI1.add hI2).add hI3)
      (Eventually.of_forall fun x => sq_deriv_trial_le hℓ hδ hM x)
  have e1 := integral_add (hI1.add hI2) hI3
  have e2 := integral_add hI1 hI2
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hℓ.le,
    integral_cos_sq_scaled hℓ, integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith)] at key
  simp only [smul_eq_mul] at key
  linarith

/-- `φ_δ² ≤ φ_δ · sin (π x / ℓ)`, because the cut-off takes values in `[0, 1]`. -/
theorem sq_trial_le_trial_mul_sin (ℓ δ x : ℝ) :
    trial ℓ δ x ^ 2 ≤ trial ℓ δ x * Real.sin (π * x / ℓ) := by
  unfold trial
  have h := mul_nonneg (mul_nonneg (sq_nonneg (Real.sin (π * x / ℓ))) (cutoff_nonneg ℓ δ x))
    (sub_nonneg.2 (cutoff_le_one ℓ δ x))
  nlinarith

/-- The integral of `φ_δ²` over the line is the integral over `[0, ℓ]`. -/
theorem intervalIntegral_trial_sq {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) :
    ∫ x in (0 : ℝ)..ℓ, trial ℓ δ x ^ 2 = ∫ x, trial ℓ δ x ^ 2 := by
  rw [intervalIntegral.integral_of_le hℓ.le]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [trial_eq_zero_of_notMem hδ fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩]
  simp

/-- `L²` distance on `[0, ℓ]` between the normalised trial function and the normalised first
Dirichlet eigenfunction `√(2/ℓ) sin(πx/ℓ)`. -/
theorem integral_sq_normalized_trial_sub_le {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hδℓ : δ ≤ ℓ / 16) :
    ∫ x in (0 : ℝ)..ℓ, ((Real.sqrt (∫ y, trial ℓ δ y ^ 2))⁻¹ * trial ℓ δ x -
        Real.sqrt (2 / ℓ) * Real.sin (π * x / ℓ)) ^ 2 ≤ 16 * δ / ℓ := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ y, trial ℓ δ y ^ 2 := ⟨_, rfl⟩
  rw [← hN]
  have hNge : ℓ / 2 - 4 * δ ≤ N := hN ▸ integral_trial_sq_ge hℓ hδ
  have hNpos : 0 < N := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (Real.sqrt N)⁻¹ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.sqrt (2 / ℓ) := ⟨_, rfl⟩
  rw [← hr, ← hq]
  have hr0 : 0 ≤ r := hr ▸ inv_nonneg.2 (Real.sqrt_nonneg _)
  have hq0 : 0 ≤ q := hq ▸ Real.sqrt_nonneg _
  have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hr2 : r ^ 2 * N = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne']
  have hrN : r * N = Real.sqrt N := by
    rw [hr, inv_mul_eq_div, Real.div_sqrt]
  have hq2 : q ^ 2 * (ℓ / 2) = 1 := by
    rw [hq, Real.sq_sqrt (by positivity)]
    field_simp
  have hqN : 1 - 8 * δ / ℓ ≤ q * Real.sqrt N := by
    rw [hq, ← Real.sqrt_mul (by positivity)]
    have h0 : 0 ≤ 1 - 8 * δ / ℓ := by
      rw [sub_nonneg, div_le_one hℓ]; linarith
    have h1 : 1 - 8 * δ / ℓ ≤ 1 := by
      have : 0 ≤ 8 * δ / ℓ := by positivity
      linarith
    apply Real.le_sqrt_of_sq_le
    calc (1 - 8 * δ / ℓ) ^ 2 ≤ 1 - 8 * δ / ℓ := by nlinarith
      _ = 2 / ℓ * (ℓ / 2 - 4 * δ) := by field_simp; ring
      _ ≤ 2 / ℓ * N := mul_le_mul_of_nonneg_left hNge (by positivity)
  have hTc : Continuous (trial ℓ δ) := (contDiff_trial ℓ δ).continuous
  have hsc : Continuous fun x : ℝ => Real.sin (π * x / ℓ) := by fun_prop
  have hI1 : IntervalIntegrable (fun x => (r * trial ℓ δ x - q * Real.sin (π * x / ℓ)) ^ 2)
      volume 0 ℓ :=
    (((continuous_const.mul hTc).sub (continuous_const.mul hsc)).pow 2).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun x => (r ^ 2 - 2 * r * q) * trial ℓ δ x ^ 2) volume 0 ℓ :=
    (continuous_const.mul (hTc.pow 2)).intervalIntegrable _ _
  have hI3 : IntervalIntegrable (fun x => q ^ 2 * Real.sin (π * x / ℓ) ^ 2) volume 0 ℓ :=
    (continuous_const.mul (hsc.pow 2)).intervalIntegrable _ _
  have hle : ∫ x in (0 : ℝ)..ℓ, (r * trial ℓ δ x - q * Real.sin (π * x / ℓ)) ^ 2 ≤
      ∫ x in (0 : ℝ)..ℓ, ((r ^ 2 - 2 * r * q) * trial ℓ δ x ^ 2 +
        q ^ 2 * Real.sin (π * x / ℓ) ^ 2) := by
    refine intervalIntegral.integral_mono_on hℓ.le hI1 (hI2.add hI3) fun x _ => ?_
    have h := mul_nonneg (mul_nonneg hr0 hq0) (sub_nonneg.2 (sq_trial_le_trial_mul_sin ℓ δ x))
    nlinarith
  rw [intervalIntegral.integral_add hI2 hI3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_trial_sq hℓ hδ, ← hN,
    integral_sin_sq_scaled hℓ, hq2] at hle
  have e : (r ^ 2 - 2 * r * q) * N + 1 = 2 - 2 * (q * Real.sqrt N) := by
    rw [← hrN]
    linear_combination hr2
  rw [e] at hle
  have e2 : 16 * δ / ℓ = 2 - 2 * (1 - 8 * δ / ℓ) := by ring
  rw [e2]
  linarith

end DirichletTestFunctions

/-! ### Approximants of the first Dirichlet eigenfunction -/

open DirichletTestFunctions in
/-- "Smooth interior test functions approximate the first Dirichlet eigenfunction with convergent
Dirichlet energy" (Sec. S2).  For every `ℓ > 0` and `ε > 0` there is a smooth `φ` supported in a
segment `[a, b] ⊆ (0, ℓ)`, normalised by `∫ φ² = 1`, whose Dirichlet energy `∫ (φ')²` exceeds the
lowest Dirichlet eigenvalue `π²/ℓ²` of `[0, ℓ]` by at most `ε`, and whose `L²` distance on
`[0, ℓ]` to the normalised first Dirichlet eigenfunction `√(2/ℓ) sin(πx/ℓ)` is at most `√ε`.
(That `∫ (φ')² ≥ π²/ℓ²` is `isGLB_dirichlet_energy`.) -/
theorem exists_testFunction_approx (ℓ : ℝ) (hℓ : 0 < ℓ) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∃ a b, 0 < a ∧ a < b ∧ b < ℓ ∧ tsupport φ ⊆ Set.Icc a b) ∧
      ∫ x, φ x ^ 2 = 1 ∧ ∫ x, deriv φ x ^ 2 ≤ Real.pi ^ 2 / ℓ ^ 2 + ε ∧
      ∫ x in (0 : ℝ)..ℓ, (φ x - Real.sqrt (2 / ℓ) * Real.sin (Real.pi * x / ℓ)) ^ 2 ≤ ε := by
  obtain ⟨M, -, hM⟩ := exists_abs_deriv_smoothTransition_le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (π / ℓ * (1 + 4 * M)) ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ sq_nonneg _
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * K + 4 * (π ^ 2 / ℓ ^ 2 + ε) := ⟨_, rfl⟩
  have hCpos : 0 < C := by rw [hC]; positivity
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ℓ / 16 ∧ δ * C ≤ ε * ℓ / 2 ∧ 16 * δ / ℓ ≤ ε := by
    refine ⟨min (min (ℓ / 16) (ε * ℓ / (2 * C))) (ε * ℓ / 16),
      lt_min (lt_min (by positivity) (by positivity)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
    · calc min (min (ℓ / 16) (ε * ℓ / (2 * C))) (ε * ℓ / 16) * C ≤ ε * ℓ / (2 * C) * C :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hCpos.le
        _ = ε * ℓ / 2 := by field_simp
    · rw [div_le_iff₀ hℓ]
      have h := min_le_right (min (ℓ / 16) (ε * ℓ / (2 * C))) (ε * ℓ / 16)
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ x, trial ℓ δ x ^ 2 := ⟨_, rfl⟩
  have hNge : ℓ / 2 - 4 * δ ≤ N := hN ▸ integral_trial_sq_ge hℓ hδ
  have hNpos : 0 < N := by linarith
  have hD : ∫ x, deriv (trial ℓ δ) x ^ 2 ≤ π ^ 2 / (2 * ℓ) + 2 * δ * K :=
    hK ▸ integral_deriv_trial_sq_le hℓ hδ hM
  refine ⟨fun x => (Real.sqrt N)⁻¹ * trial ℓ δ x, ?_, ⟨δ, ℓ - δ, hδ, by linarith, by linarith, ?_⟩,
    ?_, ?_, ?_⟩
  · exact contDiff_const.mul (contDiff_trial ℓ δ)
  · refine closure_minimal (fun x hx => ?_) isClosed_Icc
    by_contra h
    exact hx (by simp [trial_eq_zero_of_notMem hδ h])
  · have h1 : ∀ x, ((Real.sqrt N)⁻¹ * trial ℓ δ x) ^ 2 = N⁻¹ * trial ℓ δ x ^ 2 := fun x => by
      rw [mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
    simp_rw [h1]
    rw [integral_const_mul, ← hN]
    exact inv_mul_cancel₀ hNpos.ne'
  · have h1 : ∀ x, deriv (fun x => (Real.sqrt N)⁻¹ * trial ℓ δ x) x ^ 2 =
        N⁻¹ * deriv (trial ℓ δ) x ^ 2 := fun x => by
      rw [deriv_const_mul_field, mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
    simp_rw [h1]
    rw [integral_const_mul, inv_mul_le_iff₀ hNpos]
    have h2 : ℓ / 2 * (π ^ 2 / ℓ ^ 2) = π ^ 2 / (2 * ℓ) := by field_simp
    have h3 : 0 ≤ π ^ 2 / ℓ ^ 2 + ε := by positivity
    calc ∫ x, deriv (trial ℓ δ) x ^ 2 ≤ π ^ 2 / (2 * ℓ) + 2 * δ * K := hD
      _ ≤ (ℓ / 2 - 4 * δ) * (π ^ 2 / ℓ ^ 2 + ε) := by
          rw [hC] at hδ2
          nlinarith
      _ ≤ N * (π ^ 2 / ℓ ^ 2 + ε) := mul_le_mul_of_nonneg_right hNge h3
  · rw [hN]
    exact (integral_sq_normalized_trial_sub_le hℓ hδ hδ1).trans hδ3

/-- Smooth compactly supported approximants of the first Dirichlet eigenfunction: for every
`ℓ > 0` and `ε > 0` there is a smooth `φ` supported in a segment `[a, b] ⊆ (0, ℓ)` with
`∫ φ² = 1` and Dirichlet energy `∫ (φ')² ≤ π²/ℓ² + ε`. -/
theorem exists_testFunction (ℓ : ℝ) (hℓ : 0 < ℓ) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∃ a b, 0 < a ∧ a < b ∧ b < ℓ ∧ tsupport φ ⊆ Set.Icc a b) ∧
      ∫ x, φ x ^ 2 = 1 ∧ ∫ x, deriv φ x ^ 2 ≤ Real.pi ^ 2 / ℓ ^ 2 + ε := by
  obtain ⟨φ, h1, h2, h3, h4, -⟩ := exists_testFunction_approx ℓ hℓ ε hε
  exact ⟨φ, h1, h2, h3, h4⟩

/-! ### The quantum energy inequality (11) and the pressure bound -/

/-- The integral `∫ φ²` in Eq. (11) is an honest (convergent) integral for every continuous test
function supported in a segment. -/
theorem integrable_sq_of_tsupport_subset {φ : ℝ → ℝ} (hφ : Continuous φ) {a b : ℝ}
    (hsupp : tsupport φ ⊆ Set.Icc a b) : Integrable fun x => φ x ^ 2 := by
  refine (hφ.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (K := Icc a b) isCompact_Icc fun x hx => ?_)
  have h : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
  simp [h]

/-- The integral `∫ (φ')²` in Eq. (11) is an honest (convergent) integral for every `C¹` test
function supported in a segment. -/
theorem integrable_deriv_sq_of_tsupport_subset {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {a b : ℝ}
    (hsupp : tsupport φ ⊆ Set.Icc a b) : Integrable fun x => deriv φ x ^ 2 := by
  refine ((hφ.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (K := Icc a b) isCompact_Icc fun x hx => ?_)
  have h : deriv φ x = 0 := by
    by_contra h
    exact hx (hsupp (support_deriv_subset h))
  simp [h]

/-- Eq. (11) on a segment of length `ℓ`.  If a constant `τ` satisfies the quantum energy
inequality (11) for all smooth test functions supported inside the open interval `(0, ℓ)`, then
`τ ≥ -(c/(12π)) π²/ℓ²`: the infimum `π²/ℓ²` of the Dirichlet energy enters the bound. -/
theorem qei_lower_bound_segment {τ c ℓ : ℝ} (hc : 0 ≤ c) (hℓ : 0 < ℓ)
    (hqei : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      (∃ a b, 0 < a ∧ a < b ∧ b < ℓ ∧ tsupport φ ⊆ Set.Icc a b) →
      -(c / (12 * Real.pi)) * ∫ x, deriv φ x ^ 2 ≤ τ * ∫ x, φ x ^ 2) :
    -(c / (12 * Real.pi)) * (Real.pi ^ 2 / ℓ ^ 2) ≤ τ := by
  have key : ∀ ε > 0, -(c / (12 * π)) * (π ^ 2 / ℓ ^ 2 + ε) ≤ τ := by
    intro ε hε
    obtain ⟨φ, hφ, hsupp, h1, h2⟩ := exists_testFunction ℓ hℓ ε hε
    have h := hqei φ hφ hsupp
    rw [h1, mul_one] at h
    refine le_trans ?_ h
    have hc' : 0 ≤ c / (12 * π) := by positivity
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left h2 hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨gap, hgap⟩ : ∃ gap : ℝ, gap = -(c / (12 * π)) * (π ^ 2 / ℓ ^ 2) - τ := ⟨_, rfl⟩
  have hgap_pos : 0 < gap := by linarith
  have hc1 : 0 < c + 1 := by linarith
  have hε : 0 < 12 * π * gap / (c + 1) := by positivity
  have h := key _ hε
  have e : -(c / (12 * π)) * (π ^ 2 / ℓ ^ 2 + 12 * π * gap / (c + 1)) =
      -(c / (12 * π)) * (π ^ 2 / ℓ ^ 2) - gap * (c / (c + 1)) := by
    field_simp
    ring
  rw [e] at h
  have h4 : c / (c + 1) < 1 := by rw [div_lt_one hc1]; linarith
  nlinarith

/-- `qei_lower_bound` under a weaker hypothesis: it suffices that the quantum energy inequality
(11) holds for smooth test functions supported inside the open interval `(0, 2L)`, the range of
the null coordinate `ξ` across the strip at fixed `η`. -/
theorem qei_lower_bound_of_interior {τ c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L)
    (hqei : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      (∃ a b, 0 < a ∧ a < b ∧ b < 2 * L ∧ tsupport φ ⊆ Set.Icc a b) →
      -(c / (12 * Real.pi)) * ∫ x, deriv φ x ^ 2 ≤ τ * ∫ x, φ x ^ 2) :
    -(Real.pi * c / (48 * L ^ 2)) ≤ τ := by
  have h := qei_lower_bound_segment hc (by positivity : (0 : ℝ) < 2 * L) hqei
  have e : -(c / (12 * π)) * (π ^ 2 / (2 * L) ^ 2) = -(π * c / (48 * L ^ 2)) := by
    field_simp
    ring
  rwa [e] at h

/-- If a constant `τ` (a chiral stress-tensor expectation value) satisfies the quantum energy
inequality (11) for all smooth test functions supported in a segment of length `< 2L`, then
`τ ≥ -(c/(12π)) (π/(2L))² = -πc/(48L²)`. -/
theorem qei_lower_bound {τ c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L)
    (hqei : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ a b, b - a < 2 * L ∧ tsupport φ ⊆ Set.Icc a b) →
      -(c / (12 * Real.pi)) * ∫ x, deriv φ x ^ 2 ≤ τ * ∫ x, φ x ^ 2) :
    -(Real.pi * c / (48 * L ^ 2)) ≤ τ :=
  qei_lower_bound_of_interior hc hL fun φ hφ ⟨a, b, ha, _, hb, hsupp⟩ =>
    hqei φ hφ ⟨a, b, by linarith, hsupp⟩

/-- The two ways of writing the right-hand side of the pressure bound below Eq. (11):
`-(2c/(12π)) (π/(2L))² = -πc/(24L²)`. -/
theorem casimir_pressure_eq (c : ℝ) {L : ℝ} (hL : L ≠ 0) :
    -(2 * c / (12 * Real.pi)) * (Real.pi / (2 * L)) ^ 2 = -(Real.pi * c / (24 * L ^ 2)) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- "The right-hand side is the ground-state Casimir pressure for identical conformal boundary
conditions at the two ends": with the standard Casimir energy `E₀(L) = -πc/(24L)` of a strip of
width `L` (quoted, not derived here), the ground-state pressure `-∂_L E₀(L)` equals the
right-hand side `-πc/(24L²)` of the pressure bound. -/
theorem neg_deriv_casimir_energy (c : ℝ) {L : ℝ} (hL : L ≠ 0) :
    -deriv (fun L' : ℝ => -(Real.pi * c / (24 * L'))) L = -(Real.pi * c / (24 * L ^ 2)) := by
  have h1 : HasDerivAt (fun L' : ℝ => 24 * L') 24 L := by
    simpa using (hasDerivAt_id L).const_mul (24 : ℝ)
  have h2 := ((hasDerivAt_const L (π * c)).div h1 (by positivity)).neg
  have h3 : deriv (fun L' : ℝ => -(π * c / (24 * L'))) L = _ := h2.deriv
  rw [h3]
  field_simp
  ring

/-- The pressure bound below Eq. (11): if the pressure `p` is the sum of two constants
`τξ = ⟨T_ξξ⟩`, `τη = ⟨T_ηη⟩`, each obeying the chiral quantum energy inequality (11) on segments
of length `< 2L`, then `p ≥ -(2c/(12π)) (π/(2L))² = -πc/(24L²)`. -/
theorem pressure_lower_bound {p τξ τη c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L) (hp : p = τξ + τη)
    (hξ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ a b, b - a < 2 * L ∧ tsupport φ ⊆ Set.Icc a b) →
      -(c / (12 * Real.pi)) * ∫ x, deriv φ x ^ 2 ≤ τξ * ∫ x, φ x ^ 2)
    (hη : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ a b, b - a < 2 * L ∧ tsupport φ ⊆ Set.Icc a b) →
      -(c / (12 * Real.pi)) * ∫ x, deriv φ x ^ 2 ≤ τη * ∫ x, φ x ^ 2) :
    -(Real.pi * c / (24 * L ^ 2)) ≤ p := by
  have h1 := qei_lower_bound hc hL hξ
  have h2 := qei_lower_bound hc hL hη
  have e : -(π * c / (24 * L ^ 2)) = -(π * c / (48 * L ^ 2)) + -(π * c / (48 * L ^ 2)) := by
    field_simp
    ring
  rw [hp, e]
  exact add_le_add h1 h2

/-! ### The reverse inequality: the Dirichlet eigenvalue is a lower bound -/

namespace DirichletTestFunctions

/-- Ground-state substitution (Jacobi's identity).  If `φ` is `C¹` and vanishes at the end points
of a segment `[α, β] ⊆ (x₀, x₀ + π/k)`, then `k² ∫_α^β φ² ≤ ∫_α^β φ'²`.  Indeed, with
`cot = cos(k(x - x₀))/sin(k(x - x₀))`,
`φ'² - k²φ² = (φ' - kφ cot)² + (kφ² cot)'`. -/
theorem sq_mul_integral_sq_le_of_eq_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {k x₀ α β : ℝ}
    (hk : 0 < k) (hα : x₀ < α) (hαβ : α ≤ β) (hβ : β < x₀ + π / k)
    (h0α : φ α = 0) (h0β : φ β = 0) :
    k ^ 2 * ∫ x in α..β, φ x ^ 2 ≤ ∫ x in α..β, deriv φ x ^ 2 := by
  have hsin : ∀ x ∈ Icc α β, 0 < Real.sin (k * (x - x₀)) := by
    intro x hx
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos hk (by linarith [hx.1])
    · calc k * (x - x₀) < k * (π / k) := mul_lt_mul_of_pos_left (by linarith [hx.2]) hk
        _ = π := by field_simp
  have hφd : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hφc : Continuous φ := hφ.continuous
  have hcotc : ContinuousOn (fun x => Real.cos (k * (x - x₀)) / Real.sin (k * (x - x₀)))
      (Icc α β) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (hsin x hx).ne'
  have hGderiv : ∀ x ∈ Icc α β,
      HasDerivAt (fun x => k * φ x ^ 2 * (Real.cos (k * (x - x₀)) / Real.sin (k * (x - x₀))))
        (deriv φ x ^ 2 - k ^ 2 * φ x ^ 2 -
          (deriv φ x - k * φ x * (Real.cos (k * (x - x₀)) / Real.sin (k * (x - x₀)))) ^ 2) x := by
    intro x hx
    have hs := (hsin x hx).ne'
    have h1 : HasDerivAt (fun x => k * (x - x₀)) k x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).const_mul k
    have hc : HasDerivAt (fun x => Real.cos (k * (x - x₀))) (-Real.sin (k * (x - x₀)) * k) x :=
      (Real.hasDerivAt_cos _).comp x h1
    have hsn : HasDerivAt (fun x => Real.sin (k * (x - x₀))) (Real.cos (k * (x - x₀)) * k) x :=
      (Real.hasDerivAt_sin _).comp x h1
    have hq := hc.div hsn hs
    have hp : HasDerivAt (fun x => k * φ x ^ 2) (k * (2 * φ x * deriv φ x)) x := by
      simpa using ((hφd x).pow 2).const_mul k
    have h := hp.mul hq
    convert h using 1
    simp only [Pi.div_apply]
    field_simp
    ring
  have hint1 : IntervalIntegrable (fun x => deriv φ x ^ 2 - k ^ 2 * φ x ^ 2 -
      (deriv φ x - k * φ x * (Real.cos (k * (x - x₀)) / Real.sin (k * (x - x₀)))) ^ 2)
      volume α β := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hαβ]
    exact ((hφ'c.continuousOn.pow 2).sub (continuousOn_const.mul (hφc.continuousOn.pow 2))).sub
      ((hφ'c.continuousOn.sub ((continuousOn_const.mul hφc.continuousOn).mul hcotc)).pow 2)
  have hint2 : IntervalIntegrable (fun x => deriv φ x ^ 2) volume α β :=
    (hφ'c.pow 2).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun x => k ^ 2 * φ x ^ 2) volume α β :=
    (continuous_const.mul (hφc.pow 2)).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hGderiv x (by rwa [uIcc_of_le hαβ] at hx)) hint1
  rw [h0α, h0β] at hFTC
  have hle : ∫ x in α..β, (deriv φ x ^ 2 - k ^ 2 * φ x ^ 2 -
      (deriv φ x - k * φ x * (Real.cos (k * (x - x₀)) / Real.sin (k * (x - x₀)))) ^ 2) ≤
      ∫ x in α..β, (deriv φ x ^ 2 - k ^ 2 * φ x ^ 2) :=
    intervalIntegral.integral_mono_on hαβ hint1 (hint2.sub hint3) fun x _ =>
      sub_le_self _ (sq_nonneg _)
  rw [hFTC, intervalIntegral.integral_sub hint2 hint3, intervalIntegral.integral_const_mul] at hle
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    sub_self] at hle
  linarith

end DirichletTestFunctions

open DirichletTestFunctions in
/-- **Wirtinger–Poincaré inequality** (non-sharp form used below): a `C¹` function supported in a
segment `[a, b]` of length `< ℓ` satisfies `(π/ℓ)² ∫ φ² ≤ ∫ φ'²`. -/
theorem sq_mul_integral_sq_le_integral_deriv_sq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {a b ℓ : ℝ}
    (hsupp : tsupport φ ⊆ Icc a b) (hℓ : b - a < ℓ) (hℓ0 : 0 < ℓ) :
    (π / ℓ) ^ 2 * ∫ x, φ x ^ 2 ≤ ∫ x, deriv φ x ^ 2 := by
  wlog hab : a ≤ b generalizing b
  · exact this (b := a) (hsupp.trans (Icc_subset_Icc_right (le_of_not_ge hab)))
      (by simpa using hℓ0) le_rfl
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (ℓ - (b - a)) / 4 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; linarith
  have hk : 0 < π / ℓ := div_pos Real.pi_pos hℓ0
  have hπk : π / (π / ℓ) = ℓ := by field_simp
  have hz : ∀ x, x ∉ Icc a b → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
  have hz' : ∀ x, x ∉ Icc a b → deriv φ x = 0 := fun x hx => by
    by_contra h
    exact hx (hsupp (support_deriv_subset h))
  have hsub : ∀ x, x ∉ Ioc (a - η) (b + η) → x ∉ Icc a b := fun x hx hx' =>
    hx ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hαβ : a - η ≤ b + η := by linarith
  have h := sq_mul_integral_sq_le_of_eq_zero hφ (k := π / ℓ) (x₀ := a - 2 * η) (α := a - η)
    (β := b + η) hk (by linarith) hαβ (by rw [hπk, hη]; linarith)
    (hz _ fun h => by linarith [h.1]) (hz _ fun h => by linarith [h.2])
  rw [intervalIntegral.integral_of_le hαβ, intervalIntegral.integral_of_le hαβ,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hz x (hsub x hx)]; simp),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hz' x (hsub x hx)]; simp)] at h
  exact h

/-- **Wirtinger–Poincaré inequality** with the sharp constant: a `C¹` function supported in a
segment `[a, b]` satisfies `π²/(b-a)² ∫ φ² ≤ ∫ φ'²`; `π²/(b-a)²` is the lowest Dirichlet
eigenvalue of the segment. -/
theorem dirichlet_eigenvalue_mul_integral_sq_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {a b : ℝ}
    (hab : a < b) (hsupp : tsupport φ ⊆ Icc a b) :
    π ^ 2 / (b - a) ^ 2 * ∫ x, φ x ^ 2 ≤ ∫ x, deriv φ x ^ 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hev : ∀ᶠ ℓ in 𝓝[>] (b - a),
      π ^ 2 * ∫ x, φ x ^ 2 ≤ (∫ x, deriv φ x ^ 2) * ℓ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    have hℓ0 : 0 < ℓ := hba.trans hℓ
    have h := sq_mul_integral_sq_le_integral_deriv_sq hφ hsupp hℓ hℓ0
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    exact h
  have ht : Tendsto (fun ℓ : ℝ => (∫ x, deriv φ x ^ 2) * ℓ ^ 2) (𝓝[>] (b - a))
      (𝓝 ((∫ x, deriv φ x ^ 2) * (b - a) ^ 2)) :=
    ((continuous_const.mul (continuous_id.pow 2)).tendsto _).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht hev

/-- "For `∫ φ² = 1`, the infimum of `∫ (φ')²` is the lowest Dirichlet eigenvalue": over smooth
test functions supported in a segment of length `< ℓ` and normalised by `∫ φ² = 1`, the greatest
lower bound of the Dirichlet energy `∫ (φ')²` is exactly `π²/ℓ²`. -/
theorem isGLB_dirichlet_energy {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsGLB {E : ℝ | ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
        (∃ a b, b - a < ℓ ∧ tsupport φ ⊆ Set.Icc a b) ∧
        ∫ x, φ x ^ 2 = 1 ∧ ∫ x, deriv φ x ^ 2 = E} (Real.pi ^ 2 / ℓ ^ 2) := by
  constructor
  · rintro E ⟨φ, hφ, ⟨a, b, hab, hs⟩, h1, rfl⟩
    have h := sq_mul_integral_sq_le_integral_deriv_sq (hφ.of_le (by simp)) hs hab hℓ
    rwa [h1, mul_one, div_pow] at h
  · intro m hm
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨φ, hφ, ⟨a, b, ha, hab, hb, hs⟩, h1, h2⟩ := exists_testFunction ℓ hℓ ε hε
    exact (hm ⟨φ, hφ, ⟨a, b, by linarith, hs⟩, h1, rfl⟩).trans h2

/-- "At fixed `η`, the coordinate `ξ = η - 2y` ranges over an interval of length `2L`.  For
`∫ φ² = 1`, the infimum of `∫ (φ')²` is the lowest Dirichlet eigenvalue `π²/(2L)²`" (here with
`ℓ` in place of `2L`): over smooth test functions supported inside the open interval `(0, ℓ)` and
normalised by `∫ φ² = 1`, the greatest lower bound of the Dirichlet energy `∫ (φ')²` is exactly
`π²/ℓ²`. -/
theorem isGLB_dirichlet_energy_interior {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsGLB {E : ℝ | ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
        (∃ a b, 0 < a ∧ a < b ∧ b < ℓ ∧ tsupport φ ⊆ Set.Icc a b) ∧
        ∫ x, φ x ^ 2 = 1 ∧ ∫ x, deriv φ x ^ 2 = E} (Real.pi ^ 2 / ℓ ^ 2) := by
  constructor
  · rintro E ⟨φ, hφ, ⟨a, b, ha, hab, hb, hs⟩, h1, rfl⟩
    have h := sq_mul_integral_sq_le_integral_deriv_sq (hφ.of_le (by simp)) hs
      (by linarith : b - a < ℓ) hℓ
    rwa [h1, mul_one, div_pow] at h
  · intro m hm
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨φ, hφ, hsupp, h1, h2⟩ := exists_testFunction ℓ hℓ ε hε
    exact (hm ⟨φ, hφ, hsupp, h1, rfl⟩).trans h2

/-- Converse of `qei_lower_bound`: every constant `τ ≥ -πc/(48L²)` satisfies the inequality (11)
for all smooth test functions supported in a segment of length `< 2L`. -/
theorem qei_of_lower_bound {τ c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L)
    (hτ : -(Real.pi * c / (48 * L ^ 2)) ≤ τ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∃ a b, b - a < 2 * L ∧ tsupport φ ⊆ Set.Icc a b) :
    -(c / (12 * Real.pi)) * ∫ x, deriv φ x ^ 2 ≤ τ * ∫ x, φ x ^ 2 := by
  obtain ⟨a, b, hab, hs⟩ := hsupp
  have hP := sq_mul_integral_sq_le_integral_deriv_sq (hφ.of_le (by simp)) hs hab
    (by positivity)
  have hN : 0 ≤ ∫ x, φ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hc' : 0 ≤ c / (12 * π) := by positivity
  calc -(c / (12 * π)) * ∫ x, deriv φ x ^ 2
      ≤ -(c / (12 * π)) * ((π / (2 * L)) ^ 2 * ∫ x, φ x ^ 2) := by
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left hP hc'
    _ = -(π * c / (48 * L ^ 2)) * ∫ x, φ x ^ 2 := by
        field_simp
        ring
    _ ≤ τ * ∫ x, φ x ^ 2 := mul_le_mul_of_nonneg_right hτ hN

/-- For a constant `τ`, the quantum energy inequality (11) on all segments of length `< 2L` is
*equivalent* to `τ ≥ -(c/(12π)) (π/(2L))² = -πc/(48L²)`. -/
theorem qei_iff {τ c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L) :
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ a b, b - a < 2 * L ∧ tsupport φ ⊆ Set.Icc a b) →
      -(c / (12 * Real.pi)) * ∫ x, deriv φ x ^ 2 ≤ τ * ∫ x, φ x ^ 2) ↔
    -(Real.pi * c / (48 * L ^ 2)) ≤ τ :=
  ⟨qei_lower_bound hc hL, fun h φ hφ hs => qei_of_lower_bound hc hL h φ hφ hs⟩

end ImpurityBound

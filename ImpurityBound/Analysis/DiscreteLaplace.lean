import Mathlib

/-!
# Partition sums `Z(β) = ∑ₙ wₙ e^{-β Eₙ}` (module M04)

This file contains the real analysis of "discrete Laplace transforms"
`laplaceSum w E β = ∑' n, w n * exp (-(β * E n))` with nonnegative weights `w` over an arbitrary
index type, assumed to converge for every `β > 0`.  In the paper
*Bulk Entanglement Bounds Quantum Impurity Entropy from Below* such sums occur as

* the open-channel thermal trace `Z(L, β) = Tr e^{-β H_BB(L)}` (Eq. (6), `w = 1`, `E` the
  spectrum of the strip Hamiltonian), and
* the closed-channel norm `‖e^{-π u D} |B_β⟩‖² = ∑ₙ |⟨n|B_β⟩|² e^{-2π u Δₙ}` (Eq. (6),
  `wₙ = |⟨n|B_β⟩|²`, `E` the spectrum of the dilatation operator `D`, `β ↔ 2πu`).

No physical input is used here: everything is proved from the two hypotheses
`hw : ∀ n, 0 ≤ w n` and `hS : ∀ β, 0 < β → Summable (fun n => w n * exp (-(β * E n)))`
("finite Gibbs trace for every `β > 0`").

## Statements of the paper formalized here

* **"At fixed `L` the latter increases upon cooling because the strip has nonnegative Gibbs
  entropy"** (main text, before Eq. (9), for `F_BB(L,T) = -T log Z(L, 1/T)`):
  `gibbsEntropy_nonneg`, `gibbsEntropy_eq_tsum` (`S = -∑ pₙ log pₙ`), `deriv_freeEnergy`
  (`F' = -S`), `freeEnergy_antitoneOn`.
* **"applying `1 - β∂_β` recovers the strip entropy"** (Sec. S2, cf. Eq. (8)): `gibbsEntropy_eq`.
* **"By convexity, the forward and backward difference quotients of `log Z` bracket its `β`
  derivative"** (Sec. S2): `convexOn_log_laplaceSum`; smoothness of `Z` and `log Z`:
  `contDiffOn_laplaceSum`, `contDiffOn_log_laplaceSum`; termwise differentiation
  `hasDerivAt_laplaceMoment` and `deriv_log_laplaceSum` (`∂_β log Z = -⟨E⟩`, the identity behind
  `∂_u log a₀(u) = π⟨D⟩_{ψ_u}` used after Eq. (16)).
* **Eq. (19)** ("increasing the aspect ratio from one to `u ≥ 1` suppresses the relative
  contribution of a state of dimension `Δ` by `e^{-2π(u-1)Δ}`"): `laplaceSum_gap_tail` and its
  ratio form `laplaceSum_gap_tail_ratio`; `tendsto_laplaceSum_atTop` ("propagation over a long
  strip projects onto the bulk vacuum").
* **Sec. S5**, the display
  `⟨e^{|β₀H|/m}⟩ ≤ [Z(L, β₀(w - 1/m)) + Z(L, β₀(w + 1/m))] / Z(L, β₀w)`
  (`tsum_exp_abs_mul_le`), "It follows that `⟨|β₀H|³⟩ = O(m³)`" (`laplaceAbsMoment_le`),
  "The third derivative of `log Z` with respect to `w` is minus the third centered moment of
  `β₀H`" (`iteratedDeriv_three_log_laplaceSum`, `tsum_centered_cube`), "so `J_m''' = O(m³)`"
  (`abs_iteratedDeriv_three_log_laplaceSum_le` and, in the rescaled variable `β = β₀ w` of the
  paper, `abs_iteratedDeriv_three_log_laplaceSum_const_mul_le`).  The explicit constant is
  `48 = 8 · 3!`: `|κ₃| ≤ 8 ⟨|E|³⟩` and `|x|³ ≤ 3! e^{|x|}`.

## Conventions

* `laplaceMoment w E k β = ∑' n, w n * E n ^ k * exp (-(β * E n))`, so that
  `laplaceMoment w E 0 = laplaceSum w E` and
  `d/dβ laplaceMoment w E k = - laplaceMoment w E (k+1)` on `(0, ∞)`.
* The hypothesis `hS` is written `∀ β, 0 < β → …` (the blueprint's `∀ β > 0, …` unfolds to this).
* For the unweighted theorems (`gibbsEntropy`, free energy) the summability hypothesis is stated
  in the simplified form `∀ β, 0 < β → Summable (fun n => exp (-(β * E n)))`;
  `laplaceSum_one` rewrites `laplaceSum 1 E β` as `∑' n, exp (-(β * E n))`.
* Auxiliary scalar inequalities live in the namespace `ImpurityBound.DiscreteLaplace`.
-/

open scoped ContDiff Topology
open Filter

namespace ImpurityBound

variable {κ : Type*}

/-- The partition sum `Z(β) = ∑ₙ wₙ e^{-β Eₙ}` (open channel: `w = 1`, `E` the spectrum of the
strip Hamiltonian, `Z = Tr e^{-βH}`; closed channel: `wₙ = |⟨n|B⟩|²`, `E` the spectrum of `D`). -/
noncomputable def laplaceSum (w E : κ → ℝ) (β : ℝ) : ℝ :=
  ∑' n, w n * Real.exp (-(β * E n))

/-- The `k`-th moment sum `∑ₙ wₙ Eₙ^k e^{-β Eₙ}`. -/
noncomputable def laplaceMoment (w E : κ → ℝ) (k : ℕ) (β : ℝ) : ℝ :=
  ∑' n, w n * E n ^ k * Real.exp (-(β * E n))

/-- The `k`-th absolute moment sum `∑ₙ wₙ |Eₙ|^k e^{-β Eₙ}`. -/
noncomputable def laplaceAbsMoment (w E : κ → ℝ) (k : ℕ) (β : ℝ) : ℝ :=
  ∑' n, w n * |E n| ^ k * Real.exp (-(β * E n))

/-- The zeroth moment is the partition sum. -/
theorem laplaceMoment_zero (w E : κ → ℝ) : laplaceMoment w E 0 = laplaceSum w E := by
  funext β
  simp [laplaceMoment, laplaceSum]

/-- The zeroth absolute moment is the partition sum. -/
theorem laplaceAbsMoment_zero (w E : κ → ℝ) : laplaceAbsMoment w E 0 = laplaceSum w E := by
  funext β
  simp [laplaceAbsMoment, laplaceSum]

/-- The unweighted partition sum is the honest trace `∑ₙ e^{-βEₙ}`. -/
theorem laplaceSum_one (E : κ → ℝ) (β : ℝ) :
    laplaceSum 1 E β = ∑' n, Real.exp (-(β * E n)) := by
  simp [laplaceSum]

/-! ### Scalar inequalities (auxiliary) -/

namespace DiscreteLaplace

/-- `|x|^k ≤ k! e^{|x|}`. -/
theorem abs_pow_le_factorial_mul_exp_abs (x : ℝ) (k : ℕ) :
    |x| ^ k ≤ (k.factorial : ℝ) * Real.exp |x| := by
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hk] at h
  linarith [h]

/-- `e^{|x|} ≤ e^x + e^{-x}`. -/
theorem exp_abs_le_add (x : ℝ) : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    linarith [Real.exp_pos x, Real.exp_pos (-x)]

/-- `|x|^k e^{-βx} ≤ (k!/δ^k) (e^{-(β-δ)x} + e^{-(β+δ)x})`. -/
theorem abs_pow_mul_exp_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (β x : ℝ) :
    |x| ^ k * Real.exp (-(β * x)) ≤
      (k.factorial : ℝ) / δ ^ k *
        (Real.exp (-((β - δ) * x)) + Real.exp (-((β + δ) * x))) := by
  have hk : (0 : ℝ) ≤ k.factorial := by positivity
  have h1 : |δ * x| ^ k ≤ (k.factorial : ℝ) * (Real.exp (δ * x) + Real.exp (-(δ * x))) :=
    (abs_pow_le_factorial_mul_exp_abs (δ * x) k).trans
      (mul_le_mul_of_nonneg_left (exp_abs_le_add (δ * x)) hk)
  have h4 : |δ * x| ^ k = δ ^ k * |x| ^ k := by rw [abs_mul, abs_of_pos hδ, mul_pow]
  have e1 : Real.exp (-((β - δ) * x)) = Real.exp (δ * x) * Real.exp (-(β * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-((β + δ) * x)) = Real.exp (-(δ * x)) * Real.exp (-(β * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, ← add_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ k)]
  calc |x| ^ k * δ ^ k = |δ * x| ^ k := by rw [h4]; ring
    _ ≤ _ := h1

/-- For `a ≤ y ≤ b`: `e^{-yx} ≤ e^{-ax} + e^{-bx}`. -/
theorem exp_neg_mul_le_of_mem_Icc {a b y : ℝ} (hy : y ∈ Set.Icc a b) (x : ℝ) :
    Real.exp (-(y * x)) ≤ Real.exp (-(a * x)) + Real.exp (-(b * x)) := by
  rcases le_total 0 x with hx | hx
  · have : Real.exp (-(y * x)) ≤ Real.exp (-(a * x)) :=
      Real.exp_le_exp.2 (by nlinarith [hy.1])
    linarith [Real.exp_pos (-(b * x))]
  · have : Real.exp (-(y * x)) ≤ Real.exp (-(b * x)) :=
      Real.exp_le_exp.2 (by nlinarith [hy.2])
    linarith [Real.exp_pos (-(a * x))]

/-- `|x - m|³ ≤ 4|x|³ + 4|m|³`. -/
theorem abs_sub_pow_three_le (x m : ℝ) : |x - m| ^ 3 ≤ 4 * |x| ^ 3 + 4 * |m| ^ 3 := by
  have h := abs_sub x m
  have h0 := abs_nonneg (x - m)
  have ha := abs_nonneg x
  have hb := abs_nonneg m
  calc |x - m| ^ 3 ≤ (|x| + |m|) ^ 3 := pow_le_pow_left₀ h0 h 3
    _ ≤ 4 * |x| ^ 3 + 4 * |m| ^ 3 := by
      nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (|x| - |m|))]

/-- Tangent-line inequality for the cube: `0 ≤ x³ - 3t²x + 2t³` for `x, t ≥ 0`. -/
theorem cube_tangent_nonneg {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ x ^ 3 - 3 * t ^ 2 * x + 2 * t ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg hx (mul_nonneg zero_le_two ht)) (sq_nonneg (x - t))]

end DiscreteLaplace

open DiscreteLaplace

/-! ### Summability and termwise differentiation -/

section Main

variable {w E : κ → ℝ}

/-- Termwise domination `wₙ|Eₙ|^k e^{-βEₙ} ≤ (k!/δ^k)(wₙe^{-(β-δ)Eₙ} + wₙe^{-(β+δ)Eₙ})`. -/
theorem DiscreteLaplace.weight_abs_pow_mul_exp_le (hw : ∀ n, 0 ≤ w n) {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) (β : ℝ) (n : κ) :
    w n * |E n| ^ k * Real.exp (-(β * E n)) ≤
      (k.factorial : ℝ) / δ ^ k *
        (w n * Real.exp (-((β - δ) * E n)) + w n * Real.exp (-((β + δ) * E n))) := by
  have := abs_pow_mul_exp_le hδ k β (E n)
  calc w n * |E n| ^ k * Real.exp (-(β * E n))
      = w n * (|E n| ^ k * Real.exp (-(β * E n))) := by ring
    _ ≤ w n * ((k.factorial : ℝ) / δ ^ k *
          (Real.exp (-((β - δ) * E n)) + Real.exp (-((β + δ) * E n)))) :=
        mul_le_mul_of_nonneg_left this (hw n)
    _ = _ := by ring

/-- All absolute moments `∑ wₙ |Eₙ|^k e^{-βEₙ}` converge for `β > 0`. -/
theorem summable_laplaceMoment (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) (k : ℕ) {β : ℝ}
    (hβ : 0 < β) :
    Summable (fun n => w n * |E n| ^ k * Real.exp (-(β * E n))) := by
  have hδ : 0 < β / 2 := by positivity
  have h1 := hS (β - β / 2) (by linarith)
  have h2 := hS (β + β / 2) (by linarith)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((h1.add h2).mul_left ((k.factorial : ℝ) / (β / 2) ^ k))
  · have := hw n
    positivity
  · exact weight_abs_pow_mul_exp_le hw hδ k β n

/-- The signed moment series `∑ wₙ Eₙ^k e^{-βEₙ}` converges for `β > 0`. -/
theorem summable_laplaceMoment' (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) (k : ℕ) {β : ℝ}
    (hβ : 0 < β) :
    Summable (fun n => w n * E n ^ k * Real.exp (-(β * E n))) := by
  refine Summable.of_norm ?_
  refine (summable_laplaceMoment hw hS k hβ).congr fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hw n),
    abs_of_pos (Real.exp_pos _)]

/-- Partition sums with nonnegative weights are nonnegative. -/
theorem laplaceSum_nonneg (hw : ∀ n, 0 ≤ w n) (β : ℝ) : 0 ≤ laplaceSum w E β :=
  tsum_nonneg fun n => mul_nonneg (hw n) (Real.exp_pos _).le

/-- Absolute moments are nonnegative. -/
theorem laplaceAbsMoment_nonneg (hw : ∀ n, 0 ≤ w n) (k : ℕ) (β : ℝ) :
    0 ≤ laplaceAbsMoment w E k β :=
  tsum_nonneg fun n => by
    have := hw n
    positivity

/-- `|∑ wₙ Eₙ^k e^{-βEₙ}| ≤ ∑ wₙ |Eₙ|^k e^{-βEₙ}`. -/
theorem abs_laplaceMoment_le (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) (k : ℕ) {β : ℝ}
    (hβ : 0 < β) :
    |laplaceMoment w E k β| ≤ laplaceAbsMoment w E k β := by
  have h := norm_tsum_le_tsum_norm
    (f := fun n => w n * E n ^ k * Real.exp (-(β * E n))) (by
      refine (summable_laplaceMoment hw hS k hβ).congr fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hw n),
        abs_of_pos (Real.exp_pos _)])
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  refine tsum_congr fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hw n),
    abs_of_pos (Real.exp_pos _)]

/-- `∑ wₙ |Eₙ|^k e^{-βEₙ} ≤ (k!/δ^k) (Z(β-δ) + Z(β+δ))` for `0 < δ < β`. -/
theorem laplaceAbsMoment_le (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) (k : ℕ) {β δ : ℝ}
    (hδ : 0 < δ) (hβ : δ < β) :
    laplaceAbsMoment w E k β ≤
      (k.factorial : ℝ) / δ ^ k * (laplaceSum w E (β - δ) + laplaceSum w E (β + δ)) := by
  have h1 := hS (β - δ) (by linarith)
  have h2 := hS (β + δ) (by linarith)
  unfold laplaceAbsMoment laplaceSum
  rw [← h1.tsum_add h2, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n => weight_abs_pow_mul_exp_le hw hδ k β n)
    (summable_laplaceMoment hw hS k (hδ.trans hβ)) ((h1.add h2).mul_left _)

/-- Positivity of the partition sum. -/
theorem laplaceSum_pos (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {β : ℝ} (hβ : 0 < β) : 0 < laplaceSum w E β := by
  obtain ⟨n₀, hn₀⟩ := hne
  exact (hS β hβ).tsum_pos (fun n => mul_nonneg (hw n) (Real.exp_pos _).le) n₀
    (mul_pos hn₀ (Real.exp_pos _))

/-- Termwise differentiation: `d/dβ ∑ wₙEₙ^k e^{-βEₙ} = -∑ wₙEₙ^{k+1} e^{-βEₙ}`. -/
theorem hasDerivAt_laplaceMoment (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) (k : ℕ) {β : ℝ}
    (hβ : 0 < β) :
    HasDerivAt (laplaceMoment w E k) (-(laplaceMoment w E (k + 1) β)) β := by
  set u : κ → ℝ := fun n =>
    w n * |E n| ^ (k + 1) * Real.exp (-(β / 2 * E n)) +
      w n * |E n| ^ (k + 1) * Real.exp (-(3 * β / 2 * E n)) with hu_def
  have hu : Summable u :=
    (summable_laplaceMoment hw hS (k + 1) (by positivity : 0 < β / 2)).add
      (summable_laplaceMoment hw hS (k + 1) (by positivity : 0 < 3 * β / 2))
  have key := hasDerivAt_tsum_of_isPreconnected
    (g := fun n y => w n * E n ^ k * Real.exp (-(y * E n)))
    (g' := fun n y => -(w n * E n ^ (k + 1) * Real.exp (-(y * E n))))
    (t := Set.Ioo (β / 2) (3 * β / 2)) (y₀ := β) (y := β) hu isOpen_Ioo isPreconnected_Ioo
    ?_ ?_ ?_ ?_ ?_
  · have h : (∑' n, -(w n * E n ^ (k + 1) * Real.exp (-(β * E n)))) =
        -(laplaceMoment w E (k + 1) β) := by
      rw [tsum_neg]; rfl
    rw [h] at key
    exact key
  · intro n y _
    have h1 : HasDerivAt (fun y : ℝ => -(y * E n)) (-(E n)) y := by
      have h0 := ((hasDerivAt_id' y).mul_const (E n)).fun_neg
      rw [one_mul] at h0
      exact h0
    have := h1.exp.const_mul (w n * E n ^ k)
    convert this using 1
    ring
  · intro n y hy
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hw n),
      abs_of_pos (Real.exp_pos _)]
    have h1 := exp_neg_mul_le_of_mem_Icc (Set.Ioo_subset_Icc_self hy) (E n)
    have h2 : 0 ≤ w n * |E n| ^ (k + 1) := mul_nonneg (hw n) (by positivity)
    calc w n * |E n| ^ (k + 1) * Real.exp (-(y * E n))
        ≤ w n * |E n| ^ (k + 1) *
            (Real.exp (-(β / 2 * E n)) + Real.exp (-(3 * β / 2 * E n))) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = u n := by rw [hu_def]; ring
  · exact ⟨by linarith, by linarith⟩
  · exact summable_laplaceMoment' hw hS k hβ
  · exact ⟨by linarith, by linarith⟩

/-- `HasSum` form of the definition of `laplaceSum`. -/
theorem hasSum_laplaceSum (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    {β : ℝ} (hβ : 0 < β) :
    HasSum (fun n => w n * Real.exp (-(β * E n))) (laplaceSum w E β) :=
  (hS β hβ).hasSum

/-- `HasSum` form of the definition of `laplaceMoment`. -/
theorem hasSum_laplaceMoment (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) (k : ℕ) {β : ℝ}
    (hβ : 0 < β) :
    HasSum (fun n => w n * E n ^ k * Real.exp (-(β * E n))) (laplaceMoment w E k β) :=
  (summable_laplaceMoment' hw hS k hβ).hasSum

/-- `HasSum` form of the definition of `laplaceAbsMoment`. -/
theorem hasSum_laplaceAbsMoment (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) (k : ℕ) {β : ℝ}
    (hβ : 0 < β) :
    HasSum (fun n => w n * |E n| ^ k * Real.exp (-(β * E n))) (laplaceAbsMoment w E k β) :=
  (summable_laplaceMoment hw hS k hβ).hasSum

/-! ### Smoothness and the derivatives of `log Z` -/

/-- All moment sums are smooth on `(0, ∞)`. -/
theorem contDiffOn_laplaceMoment (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) (k : ℕ) :
    ContDiffOn ℝ ∞ (laplaceMoment w E k) (Set.Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun β hβ => (hasDerivAt_laplaceMoment hw hS k hβ).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun β hβ =>
      (hasDerivAt_laplaceMoment hw hS k hβ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (ih (k + 1)).neg.congr fun β hβ => ?_
    exact (hasDerivAt_laplaceMoment hw hS k hβ).deriv

/-- The partition sum is smooth on `(0, ∞)`. -/
theorem contDiffOn_laplaceSum (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) :
    ContDiffOn ℝ ∞ (laplaceSum w E) (Set.Ioi 0) := by
  rw [← laplaceMoment_zero]
  exact contDiffOn_laplaceMoment hw hS 0

/-- `Z'(β) = -∑ wₙ Eₙ e^{-βEₙ}`. -/
theorem hasDerivAt_laplaceSum (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (laplaceSum w E) (-(laplaceMoment w E 1 β)) β := by
  have := hasDerivAt_laplaceMoment hw hS 0 hβ
  rwa [laplaceMoment_zero] at this

/-- `(log Z)'(β) = -⟨E⟩_β`, in `HasDerivAt` form. -/
theorem hasDerivAt_log_laplaceSum (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun b => Real.log (laplaceSum w E b))
      (-(laplaceMoment w E 1 β / laplaceSum w E β)) β := by
  have := (hasDerivAt_laplaceSum hw hS hβ).log (laplaceSum_pos hw hS hne hβ).ne'
  convert this using 1
  ring

/-- `(log Z)'(β) = -⟨E⟩_β = -(∑ wₙEₙe^{-βEₙ}) / Z(β)`. -/
theorem deriv_log_laplaceSum (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {β : ℝ} (hβ : 0 < β) :
    deriv (fun β => Real.log (laplaceSum w E β)) β =
      -(laplaceMoment w E 1 β / laplaceSum w E β) :=
  (hasDerivAt_log_laplaceSum hw hS hne hβ).deriv

/-- `log Z` is smooth on `(0, ∞)`. -/
theorem contDiffOn_log_laplaceSum (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) :
    ContDiffOn ℝ ∞ (fun β => Real.log (laplaceSum w E β)) (Set.Ioi 0) :=
  (contDiffOn_laplaceSum hw hS).log fun _ hβ => (laplaceSum_pos hw hS hne hβ).ne'

/-- `(log Z)''(β) = ⟨E²⟩_β - ⟨E⟩_β²`, as the derivative of `deriv (log Z)`. -/
theorem hasDerivAt_deriv_log_laplaceSum (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (deriv (fun b => Real.log (laplaceSum w E b)))
      ((laplaceMoment w E 2 β * laplaceSum w E β - laplaceMoment w E 1 β ^ 2) /
        laplaceSum w E β ^ 2) β := by
  have hZ := (laplaceSum_pos hw hS hne hβ).ne'
  have h1 := hasDerivAt_laplaceMoment hw hS 1 hβ
  have h0 := hasDerivAt_laplaceSum hw hS hβ
  have h := (h1.fun_div h0 hZ).fun_neg
  have heq : deriv (fun b => Real.log (laplaceSum w E b)) =ᶠ[𝓝 β]
      fun b => -(laplaceMoment w E 1 b / laplaceSum w E b) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    exact deriv_log_laplaceSum hw hS hne hb
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  convert h using 1
  field_simp
  ring

/-- `(log Z)'''(β) = -κ₃(β)`, as the derivative of `deriv (deriv (log Z))`, where
`κ₃ = ⟨E³⟩ - 3⟨E⟩⟨E²⟩ + 2⟨E⟩³` is the third cumulant (third centred moment) of the Gibbs
state. -/
theorem hasDerivAt_deriv_deriv_log_laplaceSum (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (deriv (deriv (fun b => Real.log (laplaceSum w E b))))
      (-((laplaceMoment w E 3 β * laplaceSum w E β ^ 2
          - 3 * laplaceMoment w E 1 β * laplaceMoment w E 2 β * laplaceSum w E β
          + 2 * laplaceMoment w E 1 β ^ 3) / laplaceSum w E β ^ 3)) β := by
  have hZ := (laplaceSum_pos hw hS hne hβ).ne'
  have h2 := hasDerivAt_laplaceMoment hw hS 2 hβ
  have h1 := hasDerivAt_laplaceMoment hw hS 1 hβ
  have h0 := hasDerivAt_laplaceSum hw hS hβ
  have hN : HasDerivAt
      (fun b => laplaceMoment w E 2 b * laplaceSum w E b - laplaceMoment w E 1 b ^ 2)
      (-(laplaceMoment w E 3 β) * laplaceSum w E β
        + laplaceMoment w E 2 β * -(laplaceMoment w E 1 β)
        - 2 * laplaceMoment w E 1 β * -(laplaceMoment w E 2 β)) β := by
    have := (h2.mul h0).sub (h1.pow 2)
    convert this using 1
    simp
  have hD : HasDerivAt (fun b => laplaceSum w E b ^ 2)
      (2 * laplaceSum w E β * -(laplaceMoment w E 1 β)) β := by
    have := h0.pow 2
    convert this using 1
    simp
  have h := hN.fun_div hD (pow_ne_zero 2 hZ)
  have heq : deriv (deriv (fun b => Real.log (laplaceSum w E b))) =ᶠ[𝓝 β]
      fun b => (laplaceMoment w E 2 b * laplaceSum w E b - laplaceMoment w E 1 b ^ 2) /
        laplaceSum w E b ^ 2 := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    exact (hasDerivAt_deriv_log_laplaceSum hw hS hne hb).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  convert h using 1
  field_simp
  ring

/-- `(log Z)'' = ⟨E²⟩ - ⟨E⟩²` (the variance of the energy in the Gibbs state). -/
theorem iteratedDeriv_two_log_laplaceSum (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {β : ℝ} (hβ : 0 < β) :
    iteratedDeriv 2 (fun b => Real.log (laplaceSum w E b)) β =
      (laplaceMoment w E 2 β * laplaceSum w E β - laplaceMoment w E 1 β ^ 2) /
        laplaceSum w E β ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_log_laplaceSum hw hS hne hβ).deriv

/-- `(log Z)''' = -(⟨E³⟩ - 3⟨E⟩⟨E²⟩ + 2⟨E⟩³)`: minus the third cumulant. -/
theorem iteratedDeriv_three_log_laplaceSum (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {β : ℝ} (hβ : 0 < β) :
    iteratedDeriv 3 (fun b => Real.log (laplaceSum w E b)) β =
      -((laplaceMoment w E 3 β * laplaceSum w E β ^ 2
          - 3 * laplaceMoment w E 1 β * laplaceMoment w E 2 β * laplaceSum w E β
          + 2 * laplaceMoment w E 1 β ^ 3) / laplaceSum w E β ^ 3) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_deriv_log_laplaceSum hw hS hne hβ).deriv

/-! ### Variance, convexity of `log Z` -/

/-- `∑ wₙ (Eₙ - m)² e^{-βEₙ} = M₂ - 2 m M₁ + m² Z`. -/
theorem tsum_centered_sq (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) :
    ∑' n, w n * (E n - m) ^ 2 * Real.exp (-(β * E n)) =
      laplaceMoment w E 2 β - 2 * m * laplaceMoment w E 1 β + m ^ 2 * laplaceSum w E β := by
  have h := ((hasSum_laplaceMoment hw hS 2 hβ).sub
    ((hasSum_laplaceMoment hw hS 1 hβ).mul_left (2 * m))).add
    ((hasSum_laplaceSum hS hβ).mul_left (m ^ 2))
  rw [← h.tsum_eq]
  exact tsum_congr fun n => by ring

/-- Cauchy–Schwarz / nonnegativity of the variance: `M₁² ≤ M₂ Z`. -/
theorem laplaceMoment_one_sq_le (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {β : ℝ} (hβ : 0 < β) :
    laplaceMoment w E 1 β ^ 2 ≤ laplaceMoment w E 2 β * laplaceSum w E β := by
  have hZ := laplaceSum_pos hw hS hne hβ
  set m := laplaceMoment w E 1 β / laplaceSum w E β with hm
  have h := tsum_centered_sq hw hS hβ m
  have hnn : 0 ≤ ∑' n, w n * (E n - m) ^ 2 * Real.exp (-(β * E n)) :=
    tsum_nonneg fun n => by
      have := hw n
      positivity
  rw [h] at hnn
  have key : (laplaceMoment w E 2 β - 2 * m * laplaceMoment w E 1 β + m ^ 2 * laplaceSum w E β)
      * laplaceSum w E β =
      laplaceMoment w E 2 β * laplaceSum w E β - laplaceMoment w E 1 β ^ 2 := by
    rw [hm]
    field_simp
    ring
  have := mul_nonneg hnn hZ.le
  rw [key] at this
  linarith

/-- The second derivative of `log Z` (the energy variance) is nonnegative. -/
theorem iteratedDeriv_two_log_laplaceSum_nonneg (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {β : ℝ} (hβ : 0 < β) :
    0 ≤ iteratedDeriv 2 (fun b => Real.log (laplaceSum w E b)) β := by
  rw [iteratedDeriv_two_log_laplaceSum hw hS hne hβ]
  exact div_nonneg (sub_nonneg.2 (laplaceMoment_one_sq_le hw hS hne hβ)) (sq_nonneg _)

/-- `log Z` is convex on `(0, ∞)` (its second derivative is the energy variance). -/
theorem convexOn_log_laplaceSum (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) :
    ConvexOn ℝ (Set.Ioi 0) (fun β => Real.log (laplaceSum w E β)) := by
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0)
    (contDiffOn_log_laplaceSum hw hS hne).continuousOn ?_ ?_ ?_
  · rw [interior_Ioi]
    exact fun β hβ =>
      (hasDerivAt_log_laplaceSum hw hS hne hβ).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    exact fun β hβ =>
      (hasDerivAt_deriv_log_laplaceSum hw hS hne hβ).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro β hβ
    have h : deriv^[2] (fun β => Real.log (laplaceSum w E β)) β =
        deriv (deriv (fun β => Real.log (laplaceSum w E β))) β := rfl
    rw [h, (hasDerivAt_deriv_log_laplaceSum hw hS hne hβ).deriv]
    exact div_nonneg (sub_nonneg.2 (laplaceMoment_one_sq_le hw hS hne hβ)) (sq_nonneg _)

/-! ### Third cumulant bound -/

/-- If `|f n| ≤ g n` with `g` summable then `|∑ f| ≤ ∑ g`. -/
theorem DiscreteLaplace.abs_tsum_le_of_abs_le {f g : κ → ℝ} (hg : Summable g)
    (h : ∀ n, |f n| ≤ g n) :
    |∑' n, f n| ≤ ∑' n, g n := by
  have hf : Summable f := Summable.of_norm_bounded hg (fun n => by simpa using h n)
  rw [abs_le]
  constructor
  · rw [← tsum_neg]
    exact Summable.tsum_le_tsum (fun n => (abs_le.1 (h n)).1) hg.neg hf
  · exact Summable.tsum_le_tsum (fun n => (abs_le.1 (h n)).2) hf hg

/-- `∑ wₙ (Eₙ - m)³ e^{-βEₙ} = M₃ - 3 m M₂ + 3 m² M₁ - m³ Z`. -/
theorem tsum_centered_cube (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) :
    ∑' n, w n * (E n - m) ^ 3 * Real.exp (-(β * E n)) =
      laplaceMoment w E 3 β - 3 * m * laplaceMoment w E 2 β
        + 3 * m ^ 2 * laplaceMoment w E 1 β - m ^ 3 * laplaceSum w E β := by
  have h := (((hasSum_laplaceMoment hw hS 3 hβ).sub
    ((hasSum_laplaceMoment hw hS 2 hβ).mul_left (3 * m))).add
    ((hasSum_laplaceMoment hw hS 1 hβ).mul_left (3 * m ^ 2))).sub
    ((hasSum_laplaceSum hS hβ).mul_left (m ^ 3))
  rw [← h.tsum_eq]
  exact tsum_congr fun n => by ring

/-- `|∑ wₙ (Eₙ - m)³ e^{-βEₙ}| ≤ 4 ∑ wₙ |Eₙ|³ e^{-βEₙ} + 4 |m|³ Z`. -/
theorem abs_tsum_centered_cube_le (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) :
    |∑' n, w n * (E n - m) ^ 3 * Real.exp (-(β * E n))| ≤
      4 * laplaceAbsMoment w E 3 β + 4 * |m| ^ 3 * laplaceSum w E β := by
  have hg := ((hasSum_laplaceAbsMoment hw hS 3 hβ).mul_left 4).add
    ((hasSum_laplaceSum hS hβ).mul_left (4 * |m| ^ 3))
  rw [← hg.tsum_eq]
  refine abs_tsum_le_of_abs_le hg.summable fun n => ?_
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (hw n), abs_of_pos (Real.exp_pos _)]
  have h3 := abs_sub_pow_three_le (E n) m
  have hwe : 0 ≤ w n * Real.exp (-(β * E n)) := mul_nonneg (hw n) (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left h3 hwe]

/-- Jensen for the cube in the Gibbs state: `|M₁|³ ≤ (∑ wₙ |Eₙ|³ e^{-βEₙ}) Z²`,
i.e. `|⟨E⟩|³ ≤ ⟨|E|³⟩`. -/
theorem abs_laplaceMoment_one_cube_le (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {β : ℝ} (hβ : 0 < β) :
    |laplaceMoment w E 1 β / laplaceSum w E β| ^ 3 * laplaceSum w E β ≤
      laplaceAbsMoment w E 3 β := by
  have hZ := laplaceSum_pos hw hS hne hβ
  set t := |laplaceMoment w E 1 β / laplaceSum w E β| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  -- the tangent-line inequality, summed against the Gibbs weights
  have hsum := (((hasSum_laplaceAbsMoment hw hS 3 hβ).sub
    ((hasSum_laplaceAbsMoment hw hS 1 hβ).mul_left (3 * t ^ 2))).add
    ((hasSum_laplaceSum hS hβ).mul_left (2 * t ^ 3)))
  have hnn : 0 ≤ laplaceAbsMoment w E 3 β - 3 * t ^ 2 * laplaceAbsMoment w E 1 β
      + 2 * t ^ 3 * laplaceSum w E β := by
    refine hsum.nonneg fun n => ?_
    have h := cube_tangent_nonneg (abs_nonneg (E n)) ht0
    have hwe : 0 ≤ w n * Real.exp (-(β * E n)) := mul_nonneg (hw n) (Real.exp_pos _).le
    nlinarith [mul_nonneg hwe h]
  -- `t Z = |M₁| ≤ A₁`
  have h1 : t * laplaceSum w E β ≤ laplaceAbsMoment w E 1 β := by
    rw [ht, abs_div, abs_of_pos hZ, div_mul_cancel₀ _ hZ.ne']
    exact abs_laplaceMoment_le hw hS 1 hβ
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg t))]

/-- `|κ₃| Z³ ≤ 8 ⟨|E|³⟩ Z³`, in unnormalised form:
`|M₃ Z² - 3 M₁ M₂ Z + 2 M₁³| ≤ 8 (∑ wₙ |Eₙ|³ e^{-βEₙ}) Z²`. -/
theorem abs_third_cumulant_le (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {β : ℝ} (hβ : 0 < β) :
    |laplaceMoment w E 3 β * laplaceSum w E β ^ 2
        - 3 * laplaceMoment w E 1 β * laplaceMoment w E 2 β * laplaceSum w E β
        + 2 * laplaceMoment w E 1 β ^ 3| ≤
      8 * laplaceAbsMoment w E 3 β * laplaceSum w E β ^ 2 := by
  have hZ := laplaceSum_pos hw hS hne hβ
  set m := laplaceMoment w E 1 β / laplaceSum w E β with hm
  have hC := tsum_centered_cube hw hS hβ m
  have hCabs := abs_tsum_centered_cube_le hw hS hβ m
  have hJ := abs_laplaceMoment_one_cube_le hw hS hne hβ
  rw [← hm] at hJ
  rw [hC] at hCabs
  have key : laplaceMoment w E 3 β * laplaceSum w E β ^ 2
        - 3 * laplaceMoment w E 1 β * laplaceMoment w E 2 β * laplaceSum w E β
        + 2 * laplaceMoment w E 1 β ^ 3 =
      (laplaceMoment w E 3 β - 3 * m * laplaceMoment w E 2 β
        + 3 * m ^ 2 * laplaceMoment w E 1 β - m ^ 3 * laplaceSum w E β) * laplaceSum w E β ^ 2 := by
    rw [hm]
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos (pow_pos hZ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos hZ 2).le
  linarith

/-- Third-derivative (third cumulant) bound used in Sec. S5 of the paper:
`⟨e^{δ|E|}⟩ ≤ (Z(β-δ)+Z(β+δ))/Z(β)`, `|x|³ ≤ 6 e^{|x|}`, `|κ₃| ≤ 8⟨|E|³⟩`, hence
`|(log Z)'''(β)| ≤ (48/δ³) (Z(β-δ)+Z(β+δ))/Z(β)`. -/
theorem abs_iteratedDeriv_three_log_laplaceSum_le (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {β δ : ℝ} (hδ : 0 < δ) (hβ : δ < β) :
    |iteratedDeriv 3 (fun b => Real.log (laplaceSum w E b)) β|
      ≤ 48 / δ ^ 3 * (laplaceSum w E (β - δ) + laplaceSum w E (β + δ)) / laplaceSum w E β := by
  have hβ0 : 0 < β := hδ.trans hβ
  have hZ := laplaceSum_pos hw hS hne hβ0
  have h8 := abs_third_cumulant_le hw hS hne hβ0
  have h6 := laplaceAbsMoment_le hw hS 3 hδ hβ
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at h6
  rw [iteratedDeriv_three_log_laplaceSum hw hS hne hβ0, abs_neg, abs_div,
    abs_of_pos (pow_pos hZ 3), div_le_div_iff₀ (pow_pos hZ 3) hZ]
  have hZ2 : 0 ≤ laplaceSum w E β ^ 2 := sq_nonneg _
  calc |laplaceMoment w E 3 β * laplaceSum w E β ^ 2
          - 3 * laplaceMoment w E 1 β * laplaceMoment w E 2 β * laplaceSum w E β
          + 2 * laplaceMoment w E 1 β ^ 3| * laplaceSum w E β
      ≤ 8 * laplaceAbsMoment w E 3 β * laplaceSum w E β ^ 2 * laplaceSum w E β :=
        mul_le_mul_of_nonneg_right h8 hZ.le
    _ = 8 * laplaceAbsMoment w E 3 β * laplaceSum w E β ^ 3 := by ring
    _ ≤ 8 * (6 / δ ^ 3 * (laplaceSum w E (β - δ) + laplaceSum w E (β + δ))) *
          laplaceSum w E β ^ 3 := by
        have := pow_pos hZ 3
        gcongr
    _ = 48 / δ ^ 3 * (laplaceSum w E (β - δ) + laplaceSum w E (β + δ)) *
          laplaceSum w E β ^ 3 := by ring

/-- The displayed inequality of Sec. S5 in unnormalised form:
`⟨e^{δ|E|}⟩_β Z(β) = ∑ wₙ e^{δ|Eₙ|} e^{-βEₙ} ≤ Z(β-δ) + Z(β+δ)`. -/
theorem tsum_exp_abs_mul_le (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) {β δ : ℝ}
    (hδ : 0 < δ) (hβ : δ < β) :
    Summable (fun n => w n * Real.exp (δ * |E n|) * Real.exp (-(β * E n))) ∧
    ∑' n, w n * Real.exp (δ * |E n|) * Real.exp (-(β * E n)) ≤
      laplaceSum w E (β - δ) + laplaceSum w E (β + δ) := by
  have h1 := hS (β - δ) (by linarith)
  have h2 := hS (β + δ) (by linarith)
  have hterm : ∀ n, w n * Real.exp (δ * |E n|) * Real.exp (-(β * E n)) ≤
      w n * Real.exp (-((β - δ) * E n)) + w n * Real.exp (-((β + δ) * E n)) := by
    intro n
    have habs : δ * |E n| = |δ * E n| := by rw [abs_mul, abs_of_pos hδ]
    have h := exp_abs_le_add (δ * E n)
    have e1 : Real.exp (-((β - δ) * E n)) = Real.exp (δ * E n) * Real.exp (-(β * E n)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-((β + δ) * E n)) = Real.exp (-(δ * E n)) * Real.exp (-(β * E n)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [habs, e1, e2]
    have hwe : 0 ≤ w n * Real.exp (-(β * E n)) := mul_nonneg (hw n) (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left h hwe]
  have hsum : Summable (fun n => w n * Real.exp (δ * |E n|) * Real.exp (-(β * E n))) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (hw n) (Real.exp_pos _).le) (Real.exp_pos _).le)
      hterm (h1.add h2)
  refine ⟨hsum, ?_⟩
  unfold laplaceSum
  rw [← h1.tsum_add h2]
  exact Summable.tsum_le_tsum hterm hsum (h1.add h2)

/-! ### Rescaling the energies (`β = β₀ w` in Sec. S5) -/

/-- Rescaling the inverse temperature is the same as rescaling the energies. -/
theorem laplaceSum_const_mul (w E : κ → ℝ) (c β : ℝ) :
    laplaceSum w (fun n => c * E n) β = laplaceSum w E (c * β) := by
  unfold laplaceSum
  refine tsum_congr fun n => ?_
  congr 2
  ring

/-- Rescaling the inverse temperature is the same as rescaling the energies. -/
theorem laplaceMoment_const_mul (w E : κ → ℝ) (c : ℝ) (k : ℕ) (β : ℝ) :
    laplaceMoment w (fun n => c * E n) k β = c ^ k * laplaceMoment w E k (c * β) := by
  unfold laplaceMoment
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have : Real.exp (-(β * (c * E n))) = Real.exp (-(c * β * E n)) := by
    congr 1
    ring
  rw [this]
  ring

/-- The summability hypothesis is stable under rescaling the energies by `c > 0`. -/
theorem summable_laplace_const_mul
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) {c : ℝ} (hc : 0 < c) :
    ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * (c * E n)))) := by
  intro β hβ
  refine (hS (c * β) (mul_pos hc hβ)).congr fun n => ?_
  congr 2
  ring

/-- The third-derivative bound in the rescaled variable, exactly as it is used in Sec. S5 of the
paper (`c = β₀`, `β = w`, `δ = 1/m`):
`|∂_w³ log Z(c w)| ≤ (48/δ³) (Z(c(w-δ)) + Z(c(w+δ))) / Z(c w)`. -/
theorem abs_iteratedDeriv_three_log_laplaceSum_const_mul_le (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {c β δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hβ : δ < β) :
    |iteratedDeriv 3 (fun b => Real.log (laplaceSum w E (c * b))) β|
      ≤ 48 / δ ^ 3 * (laplaceSum w E (c * (β - δ)) + laplaceSum w E (c * (β + δ))) /
          laplaceSum w E (c * β) := by
  have h := abs_iteratedDeriv_three_log_laplaceSum_le (E := fun n => c * E n) hw
    (summable_laplace_const_mul hS hc) hne hδ hβ
  simpa only [laplaceSum_const_mul] using h

/-- `w ↦ log Z(c w)` is smooth on `(0, ∞)` for `c > 0`. -/
theorem contDiffOn_log_laplaceSum_const_mul (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ ∞ (fun b => Real.log (laplaceSum w E (c * b))) (Set.Ioi 0) := by
  have h := contDiffOn_log_laplaceSum (E := fun n => c * E n) hw
    (summable_laplace_const_mul hS hc) hne
  simpa only [laplaceSum_const_mul] using h

/-- `w ↦ log Z(c w)` is convex on `(0, ∞)` for `c > 0`. -/
theorem convexOn_log_laplaceSum_const_mul (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n))))
    (hne : ∃ n, 0 < w n) {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Set.Ioi 0) (fun b => Real.log (laplaceSum w E (c * b))) := by
  have h := convexOn_log_laplaceSum (E := fun n => c * E n) hw
    (summable_laplace_const_mul hS hc) hne
  simpa only [laplaceSum_const_mul] using h

/-! ### Vacuum and gap: the tail estimate behind Eq. (19) -/

/-- If `E vac = 0` then `w vac ≤ Z(t)` for every `t > 0`. -/
theorem weight_vac_le_laplaceSum (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) (vac : κ)
    (hvac : E vac = 0) {t : ℝ} (ht : 0 < t) : w vac ≤ laplaceSum w E t := by
  have h := (hS t ht).le_tsum vac fun n _ => mul_nonneg (hw n) (Real.exp_pos _).le
  simp only [hvac, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  exact h

/-- Vacuum + gap: the tail estimate behind Eq. (19) of the paper.  If `E vac = 0` and all other
levels satisfy `gap ≤ Eₙ`, then for `0 < t₀ ≤ t`
`0 ≤ Z(t) - w_vac ≤ (Z(t₀) - w_vac) e^{-(t - t₀) gap}`. -/
theorem laplaceSum_gap_tail (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) (vac : κ)
    (hvac : E vac = 0) {gap : ℝ} (hgap : ∀ n, n ≠ vac → gap ≤ E n)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    0 ≤ laplaceSum w E t - w vac ∧
    laplaceSum w E t - w vac ≤ (laplaceSum w E t₀ - w vac) * Real.exp (-((t - t₀) * gap)) := by
  classical
  have key : ∀ s, 0 < s → laplaceSum w E s - w vac =
      ∑' n, if n = vac then 0 else w n * Real.exp (-(s * E n)) := by
    intro s hs
    unfold laplaceSum
    rw [(hS s hs).tsum_eq_add_tsum_ite vac, hvac]
    simp
  have summ : ∀ s, 0 < s →
      Summable (fun n => if n = vac then 0 else w n * Real.exp (-(s * E n))) := by
    intro s hs
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hS s hs)
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (hw n) (Real.exp_pos _).le
    · split_ifs
      · exact mul_nonneg (hw n) (Real.exp_pos _).le
      · exact le_rfl
  have htpos := ht₀.trans_le ht
  rw [key t htpos, key t₀ ht₀]
  refine ⟨tsum_nonneg fun n => ?_, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw n) (Real.exp_pos _).le
  · rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun n => ?_) (summ t htpos) ((summ t₀ ht₀).mul_right _)
    split_ifs with h
    · simp
    · have hE := hgap n h
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hw n)
      nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hE)]

/-- Eq. (19) of the paper in ratio form: with vacuum weight `w_vac > 0`,
`0 ≤ Z(t)/w_vac - 1 ≤ (Z(t₀)/w_vac - 1) e^{-(t - t₀) gap}` for `0 < t₀ ≤ t`.
(In the paper `t = 2πu`, `t₀ = 2π`, `gap = Δ₁`, `w_vac = z_B(β)²` and
`Z(t)/w_vac = Z(L,β) / (e^{πcu/6} z_B(β)²)`, `Z(t₀)/w_vac = a₀(1)^{-2}`.) -/
theorem laplaceSum_gap_tail_ratio (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) (vac : κ)
    (hvac : E vac = 0) (hpos : 0 < w vac) {gap : ℝ} (hgap : ∀ n, n ≠ vac → gap ≤ E n)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    0 ≤ laplaceSum w E t / w vac - 1 ∧
    laplaceSum w E t / w vac - 1 ≤
      (laplaceSum w E t₀ / w vac - 1) * Real.exp (-((t - t₀) * gap)) := by
  obtain ⟨h1, h2⟩ := laplaceSum_gap_tail hw hS vac hvac hgap ht₀ ht
  have e : ∀ s, laplaceSum w E s / w vac - 1 = (laplaceSum w E s - w vac) / w vac := fun s => by
    field_simp
  rw [e, e]
  refine ⟨div_nonneg h1 hpos.le, ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h2 hpos.le

/-- With a unique vacuum (`E vac = 0`) and a positive gap, the partition sum converges to the
vacuum weight: `Z(t) → w_vac` as `t → ∞` ("propagation over a long strip projects onto the bulk
vacuum"). -/
theorem tendsto_laplaceSum_atTop (hw : ∀ n, 0 ≤ w n)
    (hS : ∀ β, 0 < β → Summable (fun n => w n * Real.exp (-(β * E n)))) (vac : κ)
    (hvac : E vac = 0) {gap : ℝ} (hgap0 : 0 < gap) (hgap : ∀ n, n ≠ vac → gap ≤ E n) :
    Tendsto (laplaceSum w E) atTop (𝓝 (w vac)) := by
  have hlim : Tendsto (fun t : ℝ => (laplaceSum w E 1 - w vac) * Real.exp (-((t - 1) * gap)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (t - 1) * gap) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id).atTop_mul_const hgap0
    have h2 : Tendsto (fun t : ℝ => Real.exp (-((t - 1) * gap))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    simpa using h2.const_mul (laplaceSum w E 1 - w vac)
  have hsq : Tendsto (fun t => laplaceSum w E t - w vac) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact (laplaceSum_gap_tail hw hS vac hvac hgap zero_lt_one ht).1
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact (laplaceSum_gap_tail hw hS vac hvac hgap zero_lt_one ht).2
  simpa using hsq.add_const (w vac)

end Main

/-! ### The unweighted case `w = 1` (an honest trace): Gibbs entropy and free energy -/

section Gibbs

variable {E : κ → ℝ}

/-- The Gibbs (von Neumann) entropy `S(β) = log Z(β) + β ⟨E⟩_β` of the canonical ensemble with
spectrum `E` (all multiplicities one, i.e. `Z(β) = Tr e^{-βH}`).
See `gibbsEntropy_eq_tsum` for `S = -∑ pₙ log pₙ`. -/
noncomputable def gibbsEntropy (E : κ → ℝ) (β : ℝ) : ℝ :=
  Real.log (laplaceSum 1 E β) + β * laplaceMoment 1 E 1 β / laplaceSum 1 E β

/-- The constant weight `1` is nonnegative. -/
theorem DiscreteLaplace.one_weight_nonneg (n : κ) : 0 ≤ (1 : κ → ℝ) n := zero_le_one

/-- Summability of `∑ e^{-βEₙ}` in the form required by the weighted lemmas (`w = 1`). -/
theorem DiscreteLaplace.one_weight_summable
    (hS : ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E n)))) :
    ∀ β, 0 < β → Summable (fun n => (1 : κ → ℝ) n * Real.exp (-(β * E n))) := by
  simpa using hS

/-- On a nonempty index type the constant weight `1` is somewhere positive. -/
theorem DiscreteLaplace.one_weight_pos [Nonempty κ] : ∃ n : κ, 0 < (1 : κ → ℝ) n :=
  ⟨Classical.arbitrary κ, zero_lt_one⟩

/-- `Z log Z + β M₁ = ∑ e^{-βEₙ} (βEₙ + log Z)`, with all terms nonnegative. -/
theorem DiscreteLaplace.gibbs_hasSum [Nonempty κ]
    (hS : ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E n))))
    {β : ℝ} (hβ : 0 < β) :
    HasSum (fun n => Real.exp (-(β * E n)) * (β * E n + Real.log (laplaceSum 1 E β)))
      (β * laplaceMoment 1 E 1 β + laplaceSum 1 E β * Real.log (laplaceSum 1 E β)) := by
  have h1 := (hasSum_laplaceMoment one_weight_nonneg (one_weight_summable hS) 1 hβ).mul_left β
  have h0 := (hasSum_laplaceSum (one_weight_summable hS) hβ).mul_right
    (Real.log (laplaceSum 1 E β))
  convert h1.add h0 using 1
  funext n
  simp only [Pi.one_apply]
  ring

/-- Each Boltzmann weight is at most the partition sum: `βEₙ + log Z ≥ 0`. -/
theorem DiscreteLaplace.gibbs_term_nonneg [Nonempty κ]
    (hS : ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E n)))) {β : ℝ} (hβ : 0 < β) (n : κ) :
    0 ≤ β * E n + Real.log (laplaceSum 1 E β) := by
  have hle : Real.exp (-(β * E n)) ≤ laplaceSum 1 E β := by
    rw [laplaceSum_one]
    exact (hS β hβ).le_tsum n fun j _ => (Real.exp_pos _).le
  have := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at this
  linarith

/-- The Gibbs entropy is nonnegative. -/
theorem gibbsEntropy_nonneg [Nonempty κ]
    (hS : ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E n)))) {β : ℝ} (hβ : 0 < β) :
    0 ≤ gibbsEntropy E β := by
  have hZ := laplaceSum_pos one_weight_nonneg (one_weight_summable hS) one_weight_pos hβ
  have hnn : 0 ≤ β * laplaceMoment 1 E 1 β + laplaceSum 1 E β * Real.log (laplaceSum 1 E β) :=
    (gibbs_hasSum hS hβ).nonneg fun n =>
      mul_nonneg (Real.exp_pos _).le (gibbs_term_nonneg hS hβ n)
  have key : gibbsEntropy E β =
      (β * laplaceMoment 1 E 1 β + laplaceSum 1 E β * Real.log (laplaceSum 1 E β)) /
        laplaceSum 1 E β := by
    unfold gibbsEntropy
    field_simp
    ring
  rw [key]
  exact div_nonneg hnn hZ.le

/-- The Gibbs entropy is the Shannon entropy of the Boltzmann distribution
`pₙ = e^{-βEₙ}/Z`: `S = -∑ pₙ log pₙ`. -/
theorem gibbsEntropy_eq_tsum [Nonempty κ]
    (hS : ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E n)))) {β : ℝ} (hβ : 0 < β) :
    gibbsEntropy E β =
      ∑' n, Real.negMulLog (Real.exp (-(β * E n)) / laplaceSum 1 E β) := by
  have hZ := laplaceSum_pos one_weight_nonneg (one_weight_summable hS) one_weight_pos hβ
  have h := (gibbs_hasSum hS hβ).div_const (laplaceSum 1 E β)
  have key : gibbsEntropy E β =
      (β * laplaceMoment 1 E 1 β + laplaceSum 1 E β * Real.log (laplaceSum 1 E β)) /
        laplaceSum 1 E β := by
    unfold gibbsEntropy
    field_simp
    ring
  rw [key, ← h.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Real.negMulLog, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  ring

/-- `S = (1 - β ∂_β) log Z`. -/
theorem gibbsEntropy_eq [Nonempty κ]
    (hS : ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E n)))) {β : ℝ} (hβ : 0 < β) :
    gibbsEntropy E β =
      Real.log (laplaceSum 1 E β) - β * deriv (fun b => Real.log (laplaceSum 1 E b)) β := by
  rw [deriv_log_laplaceSum one_weight_nonneg (one_weight_summable hS) one_weight_pos hβ]
  unfold gibbsEntropy
  ring

/-- The free energy `F(T) = -T log Z(1/T)` has derivative `-S(1/T)`. -/
theorem hasDerivAt_freeEnergy [Nonempty κ]
    (hS : ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E n)))) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun T => -T * Real.log (laplaceSum 1 E (1 / T))) (-(gibbsEntropy E (1 / T))) T := by
  have hβ : 0 < 1 / T := by positivity
  have hZ := laplaceSum_pos one_weight_nonneg (one_weight_summable hS) one_weight_pos hβ
  have hL := hasDerivAt_log_laplaceSum one_weight_nonneg (one_weight_summable hS)
    one_weight_pos hβ
  have hinv : HasDerivAt (fun T : ℝ => 1 / T) (-(T ^ 2)⁻¹) T := by
    simpa [one_div] using hasDerivAt_inv hT.ne'
  have hcomp : HasDerivAt (fun T : ℝ => Real.log (laplaceSum 1 E (1 / T)))
      (-(laplaceMoment 1 E 1 (1 / T) / laplaceSum 1 E (1 / T)) * -(T ^ 2)⁻¹) T :=
    hL.comp T hinv
  have hprod := (hasDerivAt_id' T).fun_neg.mul hcomp
  convert hprod using 1
  unfold gibbsEntropy
  field_simp
  ring

/-- `F'(T) = -S(1/T)`. -/
theorem deriv_freeEnergy [Nonempty κ]
    (hS : ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E n)))) {T : ℝ} (hT : 0 < T) :
    deriv (fun T => -T * Real.log (laplaceSum 1 E (1 / T))) T = -(gibbsEntropy E (1 / T)) :=
  (hasDerivAt_freeEnergy hS hT).deriv

/-- The free energy `F(T) = -T log Z(1/T)` is nonincreasing in `T` (nonnegative Gibbs
entropy). -/
theorem freeEnergy_antitoneOn [Nonempty κ]
    (hS : ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E n)))) :
    AntitoneOn (fun T => -T * Real.log (laplaceSum 1 E (1 / T))) (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun T hT => (hasDerivAt_freeEnergy hS hT).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun T hT => (hasDerivAt_freeEnergy hS hT).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro T hT
    rw [deriv_freeEnergy hS hT, neg_nonpos]
    exact gibbsEntropy_nonneg hS (one_div_pos.2 hT)

end Gibbs

end ImpurityBound

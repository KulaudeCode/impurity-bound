import Mathlib

/-!
# Log-convexity, the tangent bound at `x = 1/2`, Rényi entropies and cross ratios

This file formalizes the following parts of the paper
*Bulk Entanglement Bounds Quantum Impurity Entropy from Below*.

## The second line of Eq. (3)

The paragraph after Eq. (17) reads:

> To obtain the result for arbitrary intervals, crossing of the twist-field four-point function
> gives `I⁽³⁾(x) - I⁽³⁾(1-x) = (2c/9) log (x/(1-x))`.  […]  Differentiating at `x = 1/2` gives
> `∂_{log x} I⁽³⁾ = 2c/9` there.  In radial quantization, `e^{2I⁽³⁾(x)}` is a sum of powers of
> `x` with nonnegative coefficients.  Its logarithm is therefore convex in `log x`, so `I⁽³⁾(x)`
> lies above its tangent at `x = 1/2`.  This gives the second line of Eq. (3).

The two physical inputs (crossing, and the expansion `e^{2I(x)} = ∑ₖ aₖ x^{hₖ}` with `aₖ ≥ 0`)
are *hypotheses* of the theorems below; every deduction is proved.

* `convexOn_log_tsum_exp` : "its logarithm is therefore convex in `log x`": for `aₖ ≥ 0` the
  function `t ↦ log ∑ₖ aₖ e^{hₖ t}` is convex on every convex set on which the sum converges and
  is positive (Hölder's inequality; `LogConvex.tsum_exp_interp_le` is the multiplicative form).
* `convexOn_comp_exp_of_expansion` : hence `t ↦ I(e^t)` is convex on `t < 0`, i.e. `I` is convex
  in `log x` on `0 < x < 1`.
* `tangent_bound_of_crossing` : convexity in `log x` and crossing give
  `I(x) ≥ I(1/2) + (2c/9) log (2x)` for `0 < x < 1`.  No differentiability is needed: `log x`
  and `log (1-x)` lie on opposite sides of `log (1/2)`, the chord between them has slope exactly
  `2c/9` by crossing, and a convex function lies below its chords.
* `mutualInfo_tangent_bound` : the packaged statement (expansion + crossing ⟹ tangent bound).
* `mutualInfo_eq3_second_line` : the second inequality of Eq. (3) in the form displayed there,
  `-I(1/2) - c ≥ -I(x) - c + (2c/9) log (2x)`; `mutualInfo_bound_isMaxOn_half` : "`x = 1/2` gives
  the strongest bound in the second line".
* `deriv_log_at_half` : "differentiating at `x = 1/2` gives `∂_{log x} I⁽³⁾ = 2c/9`", in the form
  `x I'(x) = 2c/9` at `x = 1/2`, assuming differentiability of `I` at `1/2`;
  `hasDerivAt_comp_exp_at_log_half` is the same statement for `t ↦ I(e^t)` at `t = log (1/2)`.
* `mutualInfo_differentiableAt`, `mutualInfo_deriv_log_at_half`, `mutualInfo_hasDerivAt_log_half`,
  `mutualInfo_tangent_at_half` : the differentiability used tacitly by the paper *follows* from
  the expansion hypothesis (termwise differentiation, `LogConvex.hasDerivAt_tsum_exp`), so under
  the hypotheses of `mutualInfo_tangent_bound` the line `t ↦ I(1/2) + (2c/9)(t - log (1/2))`
  really is the tangent of `t ↦ I(e^t)` at `t = log (1/2)`, and `I` lies above it.
* `mutualInfo_tangent_bound_sharp` : the hypotheses are satisfiable for every `c`, and the tangent
  bound is then an equality (`I(x) = (2c/9) log x`, a single power `x^{4c/9}`).

## Eq. (2) and Eq. (13)

* `renyiEntropy n t = (1/(1-n)) log t` is the Rényi entropy `S⁽ⁿ⁾(A) = (1/(1-n)) log Tr ρ_Aⁿ` as a
  function of the Rényi index and of the trace `t = Tr ρ_Aⁿ`;
  `renyiMutualInfo n t₁ t₂ t₁₂ = S⁽ⁿ⁾(A₁) + S⁽ⁿ⁾(A₂) - S⁽ⁿ⁾(A₁ ∪ A₂)` is Eq. (2).
* `trace_ratio_eq_exp_two_mutualInfo` is Eq. (13):
  `Tr ρ³_{A₁∪A₂} / (Tr ρ³_{A₁} Tr ρ³_{A₂}) = e^{2 I⁽³⁾}` (for positive traces);
  `exp_renyiMutualInfo` is the version for general `n ≠ 1`.
* `renyiMutualInfo_rescale` : "the ultraviolet divergences at the interval endpoints cancel in
  `I⁽ⁿ⁾`": multiplicative rescalings of the traces attached to the two intervals drop out.

## Cross ratios

* `crossRatio x₁ x₂ x₃ x₄ = (x₂-x₁)(x₄-x₃)/((x₃-x₁)(x₄-x₂))` (the display before Eq. (2));
  `crossRatio_pos`, `crossRatio_lt_one` : `0 < x < 1` for `x₁ < x₂ < x₃ < x₄`;
  `one_sub_crossRatio` : the crossing transformation `x ↦ 1 - x` is the cyclic relabelling.
* `crossRatio_equal_intervals_sqrt_two`, `crossRatio_unit_intervals` : "the first line uses two
  equal intervals separated by `√2 - 1` times their length": such intervals have `x = 1/2`
  (and `crossRatio_equal_intervals_eq_half_iff`: this is the only such separation).
* Sec. S3, first paragraph: "Place a twist and an antitwist at `w = 0, ∞` on the sphere.
  Reflection in the boundary of the disk `|w - √2| < 1` maps them to `1/√2, √2`.  The two pairs
  `(∞, 0)` and `(1/√2, √2)` have cross ratio `1/2` in the normalization of Eq. (13).  […] it
  contains neither branch point.  The cap coordinate `ζ = w - √2` makes this reflection
  `ζ ↦ 1/ζ̄`."
  - `circleReflection w = √2 + 1/(conj w - √2)`; `circleReflection_zero` (`0 ↦ 1/√2`),
    `tendsto_circleReflection_cobounded` (`∞ ↦ √2`), `circleReflection_add_sqrt_two`
    (`ζ ↦ 1/conj ζ` in the coordinate `ζ = w - √2`), `circleReflection_of_norm_eq_one` (the circle
    is fixed pointwise), `circleReflection_circleReflection` (involution),
    `zero_notMem_capDisk` (`0` is outside the disk; `∞` is outside by definition).
  - `tendsto_crossRatio_S3_atBot`, `tendsto_crossRatio_S3_atTop`, `tendsto_crossRatio_S3` : the
    limit `x₁ → ∞` of the cross ratio of `(x₁, 0, 1/√2, √2)` is `1/2`, i.e.
    `S3_crossRatio_value : (√2 - 1/√2)/√2 = 1/2`.

No statement of the paper is weakened.  `convexOn_log_tsum_exp`, `tangent_bound_of_crossing`,
`mutualInfo_tangent_bound` and `deriv_log_at_half` are stated exactly as in the blueprint.
-/

open Real Filter Topology Bornology
open scoped ComplexConjugate

namespace ImpurityBound

/-! ## Log-convexity of generalised power series with nonnegative coefficients -/

namespace LogConvex

/-- **Hölder's inequality for generalised power series.**  For `aₖ ≥ 0`, `θ, μ > 0`, `θ + μ = 1`,
the series `F(t) = ∑ₖ aₖ e^{hₖ t}` satisfies `F(θ t₁ + μ t₂) ≤ F(t₁)^θ F(t₂)^μ` (and converges at
`θ t₁ + μ t₂` if it converges at `t₁` and `t₂`).  In the variable `x = e^t` this says that
`∑ₖ aₖ x^{hₖ}` is multiplicatively convex. -/
theorem tsum_exp_interp_le {σ : Type*} (a h : σ → ℝ) (ha : ∀ k, 0 ≤ a k) {t₁ t₂ θ μ : ℝ}
    (hθ : 0 < θ) (hμ : 0 < μ) (hθμ : θ + μ = 1)
    (h₁ : Summable (fun k => a k * Real.exp (h k * t₁)))
    (h₂ : Summable (fun k => a k * Real.exp (h k * t₂))) :
    Summable (fun k => a k * Real.exp (h k * (θ * t₁ + μ * t₂))) ∧
    ∑' k, a k * Real.exp (h k * (θ * t₁ + μ * t₂)) ≤
      (∑' k, a k * Real.exp (h k * t₁)) ^ θ * (∑' k, a k * Real.exp (h k * t₂)) ^ μ := by
  have hpq : (θ⁻¹).HolderConjugate μ⁻¹ := Real.HolderConjugate.inv_inv hθ hμ hθμ
  set f : σ → ℝ := fun k => (a k * Real.exp (h k * t₁)) ^ θ with hf
  set g : σ → ℝ := fun k => (a k * Real.exp (h k * t₂)) ^ μ with hg
  have hf0 : ∀ k, 0 ≤ f k := fun k => Real.rpow_nonneg (mul_nonneg (ha k) (Real.exp_pos _).le) _
  have hg0 : ∀ k, 0 ≤ g k := fun k => Real.rpow_nonneg (mul_nonneg (ha k) (Real.exp_pos _).le) _
  have hfp : ∀ k, f k ^ θ⁻¹ = a k * Real.exp (h k * t₁) := fun k => by
    simp only [hf]
    rw [← Real.rpow_mul (mul_nonneg (ha k) (Real.exp_pos _).le), mul_inv_cancel₀ hθ.ne',
      Real.rpow_one]
  have hgq : ∀ k, g k ^ μ⁻¹ = a k * Real.exp (h k * t₂) := fun k => by
    simp only [hg]
    rw [← Real.rpow_mul (mul_nonneg (ha k) (Real.exp_pos _).le), mul_inv_cancel₀ hμ.ne',
      Real.rpow_one]
  have hfg : ∀ k, f k * g k = a k * Real.exp (h k * (θ * t₁ + μ * t₂)) := fun k => by
    simp only [hf, hg]
    rw [Real.mul_rpow (ha k) (Real.exp_pos _).le, Real.mul_rpow (ha k) (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul]
    have h1 : a k ^ θ * a k ^ μ = a k := by
      rw [← Real.rpow_add_of_nonneg (ha k) hθ.le hμ.le, hθμ, Real.rpow_one]
    calc a k ^ θ * Real.exp (h k * t₁ * θ) * (a k ^ μ * Real.exp (h k * t₂ * μ))
        = (a k ^ θ * a k ^ μ) * (Real.exp (h k * t₁ * θ) * Real.exp (h k * t₂ * μ)) := by ring
      _ = a k * Real.exp (h k * (θ * t₁ + μ * t₂)) := by
        rw [h1, ← Real.exp_add]; ring_nf
  have hfs : Summable fun k => f k ^ θ⁻¹ := by simpa only [hfp] using h₁
  have hgs : Summable fun k => g k ^ μ⁻¹ := by simpa only [hgq] using h₂
  have key := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hf0 hg0 hfs hgs
  simp only [hfp, hgq, hfg, one_div, inv_inv] at key
  exact key

end LogConvex

/-- A (generalised) power series with nonnegative coefficients is log-convex in `log x`:
for `aₖ ≥ 0` the function `t ↦ log ∑ₖ aₖ e^{hₖ t}` (i.e. `log ∑ₖ aₖ x^{hₖ}` in the variable
`t = log x`) is convex on any convex set `S` on which the sum converges and is positive.

This is the sentence "`e^{2I⁽³⁾(x)}` is a sum of powers of `x` with nonnegative coefficients.
Its logarithm is therefore convex in `log x`" of the paper. -/
theorem convexOn_log_tsum_exp {σ : Type*} (a h : σ → ℝ) (ha : ∀ k, 0 ≤ a k) (S : Set ℝ)
    (hS : Convex ℝ S)
    (hsum : ∀ t ∈ S, Summable (fun k => a k * Real.exp (h k * t)))
    (hpos : ∀ t ∈ S, 0 < ∑' k, a k * Real.exp (h k * t)) :
    ConvexOn ℝ S (fun t => Real.log (∑' k, a k * Real.exp (h k * t))) := by
  refine ⟨hS, ?_⟩
  intro t₁ ht₁ t₂ ht₂ θ μ hθ hμ hθμ
  simp only [smul_eq_mul]
  rcases hθ.eq_or_lt with rfl | hθ'
  · have : μ = 1 := by linarith
    subst this
    simp
  rcases hμ.eq_or_lt with rfl | hμ'
  · have : θ = 1 := by linarith
    subst this
    simp
  have hmem : θ * t₁ + μ * t₂ ∈ S := by
    simpa only [smul_eq_mul] using hS ht₁ ht₂ hθ hμ hθμ
  have key := (LogConvex.tsum_exp_interp_le a h ha hθ' hμ' hθμ (hsum t₁ ht₁) (hsum t₂ ht₂)).2
  have h1 := hpos t₁ ht₁
  have h2 := hpos t₂ ht₂
  calc Real.log (∑' k, a k * Real.exp (h k * (θ * t₁ + μ * t₂)))
      ≤ Real.log ((∑' k, a k * Real.exp (h k * t₁)) ^ θ *
          (∑' k, a k * Real.exp (h k * t₂)) ^ μ) := Real.log_le_log (hpos _ hmem) key
    _ = θ * Real.log (∑' k, a k * Real.exp (h k * t₁)) +
          μ * Real.log (∑' k, a k * Real.exp (h k * t₂)) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne',
          Real.log_rpow h1, Real.log_rpow h2]

/-- If `e^{2I(x)} = ∑ₖ aₖ x^{hₖ}` with `aₖ ≥ 0` for `0 < x < 1`, then `I` is convex in `log x`:
the function `t ↦ I(e^t)` is convex on `t < 0`. -/
theorem convexOn_comp_exp_of_expansion {σ : Type*} (I : ℝ → ℝ) (a h : σ → ℝ)
    (ha : ∀ k, 0 ≤ a k)
    (hexp : ∀ x, 0 < x → x < 1 → HasSum (fun k => a k * x ^ h k) (Real.exp (2 * I x))) :
    ConvexOn ℝ (Set.Iio 0) (fun t => I (Real.exp t)) := by
  have hE : ∀ t ∈ Set.Iio (0 : ℝ),
      HasSum (fun k => a k * Real.exp (h k * t)) (Real.exp (2 * I (Real.exp t))) := by
    intro t ht
    have := hexp (Real.exp t) (Real.exp_pos t) (Real.exp_lt_one_iff.2 ht)
    simpa only [← Real.exp_mul, mul_comm t] using this
  have hconv := convexOn_log_tsum_exp a h ha (Set.Iio 0) (convex_Iio 0)
    (fun t ht => (hE t ht).summable)
    (fun t ht => by rw [(hE t ht).tsum_eq]; exact Real.exp_pos _)
  have h2 : ConvexOn ℝ (Set.Iio 0) (fun t => 2 * I (Real.exp t)) :=
    hconv.congr (fun t ht => by simp only [(hE t ht).tsum_eq, Real.log_exp])
  have h3 := h2.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  refine h3.congr (fun t _ => ?_)
  simp only [smul_eq_mul]
  ring

/-! ## The tangent bound at `x = 1/2` -/

/-- Crossing + convexity ⟹ tangent bound at `x = 1/2` (no differentiability needed).

If `t ↦ I(e^t)` is convex on `t < 0` (i.e. `I` is convex in `log x` on `0 < x < 1`) and `I`
satisfies the crossing relation `I(x) - I(1-x) = (2c/9) log (x/(1-x))`, then
`I(x) ≥ I(1/2) + (2c/9) log (2x)` for all `0 < x < 1`.

Proof: `log (1/2)` lies between `log x` and `log (1-x)`; convexity bounds `I(1/2)` by the chord
through these two points, and by crossing the chord has slope exactly `2c/9`. -/
theorem tangent_bound_of_crossing (I : ℝ → ℝ) (c : ℝ)
    (hconv : ConvexOn ℝ (Set.Iio 0) (fun t => I (Real.exp t)))
    (hcross : ∀ x, 0 < x → x < 1 → I x - I (1 - x) = 2 * c / 9 * Real.log (x / (1 - x)))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    I (1/2) + 2 * c / 9 * Real.log (2 * x) ≤ I x := by
  have hy0 : 0 < 1 - x := by linarith
  have hy1 : 1 - x < 1 := by linarith
  rcases eq_or_ne x (1 / 2) with rfl | hne
  · norm_num
  -- the two points `log x`, `log (1 - x)` lie on opposite sides of `log (1/2)`
  have hlx : Real.log x ∈ Set.Iio (0 : ℝ) := Real.log_neg hx0 hx1
  have hly : Real.log (1 - x) ∈ Set.Iio (0 : ℝ) := Real.log_neg hy0 hy1
  have hd : Real.log (1 - x) - Real.log x ≠ 0 := by
    intro h
    have : Real.log (1 - x) = Real.log x := by linarith
    have := Real.log_injOn_pos (Set.mem_Ioi.2 hy0) (Set.mem_Ioi.2 hx0) this
    exact hne (by linarith)
  -- the weight of `log x` in the convex combination representing `log (1/2)`
  set θ : ℝ := (Real.log (1 - x) + Real.log 2) / (Real.log (1 - x) - Real.log x) with hθdef
  have hθ0 : 0 ≤ θ := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : Real.log x < Real.log (1 - x) := Real.log_lt_log hx0 (by linarith)
      have h2 : 0 < Real.log (1 - x) + Real.log 2 := by
        rw [← Real.log_mul hy0.ne' (by norm_num)]
        exact Real.log_pos (by linarith)
      exact div_nonneg h2.le (by linarith)
    · have h1 : Real.log (1 - x) < Real.log x := Real.log_lt_log hy0 (by linarith)
      have h2 : Real.log (1 - x) + Real.log 2 < 0 := by
        rw [← Real.log_mul hy0.ne' (by norm_num)]
        exact Real.log_neg (by linarith) (by linarith)
      exact div_nonneg_of_nonpos h2.le (by linarith)
  have hθ1 : 0 ≤ 1 - θ := by
    have : 1 - θ = -(Real.log x + Real.log 2) / (Real.log (1 - x) - Real.log x) := by
      rw [hθdef]; field_simp; ring
    rw [this]
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : Real.log x < Real.log (1 - x) := Real.log_lt_log hx0 (by linarith)
      have h2 : Real.log x + Real.log 2 < 0 := by
        rw [← Real.log_mul hx0.ne' (by norm_num)]
        exact Real.log_neg (by linarith) (by linarith)
      exact div_nonneg (by linarith) (by linarith)
    · have h1 : Real.log (1 - x) < Real.log x := Real.log_lt_log hy0 (by linarith)
      have h2 : 0 < Real.log x + Real.log 2 := by
        rw [← Real.log_mul hx0.ne' (by norm_num)]
        exact Real.log_pos (by linarith)
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
  have hmid : θ • Real.log x + (1 - θ) • Real.log (1 - x) = Real.log (1 / 2) := by
    simp only [smul_eq_mul, one_div, Real.log_inv]
    rw [hθdef]; field_simp; ring
  -- convexity: `I(1/2) ≤ θ I(x) + (1-θ) I(1-x)`
  have key := hconv.2 hlx hly hθ0 hθ1 (by ring)
  rw [hmid] at key
  simp only [smul_eq_mul, Real.exp_log hx0, Real.exp_log hy0,
    Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num)] at key
  -- crossing: `I(1-x) = I(x) - (2c/9)(log x - log (1-x))`
  have hc := hcross x hx0 hx1
  rw [Real.log_div hx0.ne' hy0.ne'] at hc
  have h2x : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
  have hI : I (1 - x) = I x - 2 * c / 9 * (Real.log x - Real.log (1 - x)) := by linarith
  rw [hI] at key
  have hθ' : (1 - θ) * (Real.log x - Real.log (1 - x)) = Real.log x + Real.log 2 := by
    rw [hθdef]; field_simp; ring
  have hrw : θ * I x + (1 - θ) * (I x - 2 * c / 9 * (Real.log x - Real.log (1 - x)))
      = I x - 2 * c / 9 * ((1 - θ) * (Real.log x - Real.log (1 - x))) := by ring
  rw [hrw, hθ'] at key
  rw [h2x]
  linarith

/-- Packaged: `e^{2 I(x)} = ∑ₖ aₖ x^{hₖ}` with `aₖ ≥ 0` (radial quantization), plus crossing
`I(x) - I(1-x) = (2c/9) log (x/(1-x))` ⟹ the tangent bound
`I(x) ≥ I(1/2) + (2c/9) log (2x)` for `0 < x < 1`. -/
theorem mutualInfo_tangent_bound {σ : Type*} (I : ℝ → ℝ) (c : ℝ) (a h : σ → ℝ)
    (ha : ∀ k, 0 ≤ a k)
    (hexp : ∀ x, 0 < x → x < 1 → HasSum (fun k => a k * x ^ h k) (Real.exp (2 * I x)))
    (hcross : ∀ x, 0 < x → x < 1 → I x - I (1 - x) = 2 * c / 9 * Real.log (x / (1 - x)))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    I (1/2) + 2 * c / 9 * Real.log (2 * x) ≤ I x :=
  tangent_bound_of_crossing I c (convexOn_comp_exp_of_expansion I a h ha hexp) hcross hx0 hx1

/-- **Second line of Eq. (3)**, in the form displayed in the paper:
`-I⁽³⁾(1/2) - c ≥ -I⁽³⁾(x) - c + (2c/9) log (2x)` for `0 < x < 1`. -/
theorem mutualInfo_eq3_second_line {σ : Type*} (I : ℝ → ℝ) (c : ℝ) (a h : σ → ℝ)
    (ha : ∀ k, 0 ≤ a k)
    (hexp : ∀ x, 0 < x → x < 1 → HasSum (fun k => a k * x ^ h k) (Real.exp (2 * I x)))
    (hcross : ∀ x, 0 < x → x < 1 → I x - I (1 - x) = 2 * c / 9 * Real.log (x / (1 - x)))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -I x - c + 2 * c / 9 * Real.log (2 * x) ≤ -I (1/2) - c := by
  have := mutualInfo_tangent_bound I c a h ha hexp hcross hx0 hx1
  linarith

/-- "Crossing symmetry and reflection positivity imply that `x = 1/2` gives the strongest bound
in the second line [of Eq. (3)]": the right-hand side `-I⁽³⁾(x) - c + (2c/9) log (2x)` of the
second line, as a function of `0 < x < 1`, is maximal at `x = 1/2` (where it equals
`-I⁽³⁾(1/2) - c`). -/
theorem mutualInfo_bound_isMaxOn_half {σ : Type*} (I : ℝ → ℝ) (c : ℝ) (a h : σ → ℝ)
    (ha : ∀ k, 0 ≤ a k)
    (hexp : ∀ x, 0 < x → x < 1 → HasSum (fun k => a k * x ^ h k) (Real.exp (2 * I x)))
    (hcross : ∀ x, 0 < x → x < 1 → I x - I (1 - x) = 2 * c / 9 * Real.log (x / (1 - x))) :
    IsMaxOn (fun x => -I x - c + 2 * c / 9 * Real.log (2 * x)) (Set.Ioo 0 1) (1/2) := by
  refine isMaxOn_iff.2 fun x hx => ?_
  have := mutualInfo_eq3_second_line I c a h ha hexp hcross hx.1 hx.2
  norm_num
  linarith

/-! ## The slope at `x = 1/2` -/

/-- "Differentiating at `x = 1/2` gives `∂_{log x} I⁽³⁾ = 2c/9`": if `I` satisfies the crossing
relation and is differentiable at `1/2`, then `x I'(x) = 2c/9` at `x = 1/2`. -/
theorem deriv_log_at_half (I : ℝ → ℝ) (c : ℝ)
    (hcross : ∀ x, 0 < x → x < 1 → I x - I (1 - x) = 2 * c / 9 * Real.log (x / (1 - x)))
    (hd : DifferentiableAt ℝ I (1/2)) : (1/2) * deriv I (1/2) = 2 * c / 9 := by
  have hI : HasDerivAt I (deriv I (1/2)) (1/2) := hd.hasDerivAt
  -- derivative of `x ↦ I (1 - x)` at `1/2`
  have h1 : HasDerivAt (fun x : ℝ => I (1 - x)) (-deriv I (1/2)) (1/2) := by
    have hI' : HasDerivAt I (deriv I (1/2)) (1 - 1/2) := by
      have : (1 : ℝ) - 1/2 = 1/2 := by norm_num
      rw [this]; exact hI
    exact HasDerivAt.comp_const_sub (1 : ℝ) (1/2 : ℝ) hI'
  have hL : HasDerivAt (fun x : ℝ => I x - I (1 - x)) (deriv I (1/2) - -deriv I (1/2)) (1/2) :=
    hI.sub h1
  -- derivative of the right-hand side
  have hR : HasDerivAt (fun x : ℝ => 2 * c / 9 * Real.log (x / (1 - x)))
      (2 * c / 9 * 4) (1/2) := by
    have hq : HasDerivAt (fun x : ℝ => x / (1 - x)) 4 (1/2) := by
      have := (hasDerivAt_id' (1/2 : ℝ)).div ((hasDerivAt_id' (1/2 : ℝ)).const_sub 1)
        (by norm_num : (1 : ℝ) - (1/2 : ℝ) ≠ 0)
      convert this using 1
      norm_num
    have hlog := hq.log (by norm_num : (1/2 : ℝ) / (1 - 1/2) ≠ 0)
    have := hlog.const_mul (2 * c / 9)
    convert this using 1
    norm_num
  have heq : (fun x : ℝ => I x - I (1 - x)) =ᶠ[𝓝 (1/2)]
      (fun x : ℝ => 2 * c / 9 * Real.log (x / (1 - x))) := by
    have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (1/2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [this] with x hx using hcross x hx.1 hx.2
  have := (hR.congr_of_eventuallyEq heq).unique hL
  linarith

/-- The literal form of "`∂_{log x} I⁽³⁾ = 2c/9` at `x = 1/2`": the function `t ↦ I(e^t)` of
`t = log x` has derivative `2c/9` at `t = log (1/2)`. -/
theorem hasDerivAt_comp_exp_at_log_half (I : ℝ → ℝ) (c : ℝ)
    (hcross : ∀ x, 0 < x → x < 1 → I x - I (1 - x) = 2 * c / 9 * Real.log (x / (1 - x)))
    (hd : DifferentiableAt ℝ I (1/2)) :
    HasDerivAt (fun t => I (Real.exp t)) (2 * c / 9) (Real.log (1/2)) := by
  have he : Real.exp (Real.log (1/2)) = 1/2 := Real.exp_log (by norm_num)
  have hI : HasDerivAt I (deriv I (1/2)) (Real.exp (Real.log (1/2))) := by
    rw [he]; exact hd.hasDerivAt
  have h1 : HasDerivAt (fun t => I (Real.exp t))
      (deriv I (1/2) * Real.exp (Real.log (1/2))) (Real.log (1/2)) :=
    hI.comp (Real.log (1/2)) (Real.hasDerivAt_exp (Real.log (1/2)))
  have h2 := deriv_log_at_half I c hcross hd
  have h3 : deriv I (1/2) * Real.exp (Real.log (1/2)) = 2 * c / 9 := by rw [he]; linarith
  rwa [h3] at h1

namespace LogConvex

/-- Elementary bound: for `|y - t₀| ≤ δ/2`,
`|h| e^{h y} ≤ (2/δ) (e^{h (t₀ - δ)} + e^{h (t₀ + δ)})`. -/
theorem abs_mul_exp_le {h t₀ δ y : ℝ} (hδ : 0 < δ) (hy₁ : t₀ - δ / 2 ≤ y) (hy₂ : y ≤ t₀ + δ / 2) :
    |h| * Real.exp (h * y) ≤
      2 / δ * (Real.exp (h * (t₀ - δ)) + Real.exp (h * (t₀ + δ))) := by
  have h1 : |h| * (δ / 2) ≤ Real.exp (|h| * (δ / 2)) := by
    have := Real.add_one_le_exp (|h| * (δ / 2)); linarith
  have h2 : Real.exp (|h| * (δ / 2)) * Real.exp (h * y) ≤
      Real.exp (h * (t₀ - δ)) + Real.exp (h * (t₀ + δ)) := by
    rw [← Real.exp_add]
    rcases le_or_gt 0 h with hh | hh
    · rw [abs_of_nonneg hh]
      have : h * (δ / 2) + h * y ≤ h * (t₀ + δ) := by nlinarith
      linarith [Real.exp_le_exp.2 this, Real.exp_pos (h * (t₀ - δ))]
    · rw [abs_of_neg hh]
      have : -h * (δ / 2) + h * y ≤ h * (t₀ - δ) := by nlinarith
      linarith [Real.exp_le_exp.2 this, Real.exp_pos (h * (t₀ + δ))]
  have h3 : |h| = 2 / δ * (|h| * (δ / 2)) := by field_simp
  calc |h| * Real.exp (h * y) = 2 / δ * ((|h| * (δ / 2)) * Real.exp (h * y)) := by
        rw [← mul_assoc, ← h3]
    _ ≤ 2 / δ * (Real.exp (|h| * (δ / 2)) * Real.exp (h * y)) := by
        have := Real.exp_pos (h * y)
        have hpos : 0 < 2 / δ := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 this.le) hpos.le
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Termwise differentiation of a generalised power series with nonnegative coefficients in the
interior of its domain of convergence: if `∑ₖ aₖ e^{hₖ t}` converges at `t₀ ± δ`, then it is
differentiable at `t₀` with derivative `∑ₖ aₖ hₖ e^{hₖ t₀}`. -/
theorem hasDerivAt_tsum_exp {σ : Type*} (a h : σ → ℝ) (ha : ∀ k, 0 ≤ a k) {t₀ δ : ℝ}
    (hδ : 0 < δ)
    (hm : Summable (fun k => a k * Real.exp (h k * (t₀ - δ))))
    (hp : Summable (fun k => a k * Real.exp (h k * (t₀ + δ)))) :
    HasDerivAt (fun t => ∑' k, a k * Real.exp (h k * t))
      (∑' k, a k * (h k * Real.exp (h k * t₀))) t₀ := by
  have husum : Summable (fun k : σ =>
      2 / δ * (a k * Real.exp (h k * (t₀ - δ)) + a k * Real.exp (h k * (t₀ + δ)))) :=
    (hm.add hp).mul_left _
  have hmem : t₀ ∈ Set.Ioo (t₀ - δ / 2) (t₀ + δ / 2) := ⟨by linarith, by linarith⟩
  have hderiv : ∀ (k : σ) (y : ℝ), y ∈ Set.Ioo (t₀ - δ / 2) (t₀ + δ / 2) →
      HasDerivAt (fun t : ℝ => a k * Real.exp (h k * t)) (a k * (h k * Real.exp (h k * y))) y := by
    intro k y _
    have h1 : HasDerivAt (fun t : ℝ => h k * t) (h k) y := by
      simpa using (hasDerivAt_id y).const_mul (h k)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (h k * t)) (Real.exp (h k * y) * h k) y :=
      (Real.hasDerivAt_exp (h k * y)).comp y h1
    have h3 : HasDerivAt (fun t : ℝ => a k * Real.exp (h k * t))
        (a k * (Real.exp (h k * y) * h k)) y := h2.const_mul (a k)
    rwa [mul_comm (Real.exp (h k * y)) (h k)] at h3
  have hbound : ∀ (k : σ) (y : ℝ), y ∈ Set.Ioo (t₀ - δ / 2) (t₀ + δ / 2) →
      ‖a k * (h k * Real.exp (h k * y))‖ ≤
        2 / δ * (a k * Real.exp (h k * (t₀ - δ)) + a k * Real.exp (h k * (t₀ + δ))) := by
    intro k y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha k), abs_of_pos (Real.exp_pos _)]
    have := abs_mul_exp_le (h := h k) hδ hy.1.le hy.2.le
    calc a k * (|h k| * Real.exp (h k * y))
        ≤ a k * (2 / δ * (Real.exp (h k * (t₀ - δ)) + Real.exp (h k * (t₀ + δ)))) :=
          mul_le_mul_of_nonneg_left this (ha k)
      _ = _ := by ring
  have hsum0 : Summable (fun k => a k * Real.exp (h k * t₀)) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (ha k) (Real.exp_pos _).le) (fun k => ?_)
      (hm.add hp)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (ha k)
    rcases le_or_gt 0 (h k) with hh | hh
    · have : h k * t₀ ≤ h k * (t₀ + δ) := by nlinarith
      linarith [Real.exp_le_exp.2 this, Real.exp_pos (h k * (t₀ - δ))]
    · have : h k * t₀ ≤ h k * (t₀ - δ) := by nlinarith
      linarith [Real.exp_le_exp.2 this, Real.exp_pos (h k * (t₀ + δ))]
  exact hasDerivAt_tsum_of_isPreconnected (g := fun (k : σ) (t : ℝ) => a k * Real.exp (h k * t))
    (g' := fun (k : σ) (y : ℝ) => a k * (h k * Real.exp (h k * y)))
    husum isOpen_Ioo isPreconnected_Ioo hderiv hbound hmem hsum0 hmem

end LogConvex

/-- Under the expansion hypothesis `e^{2I(x)} = ∑ₖ aₖ x^{hₖ}` (`aₖ ≥ 0`, `0 < x < 1`), the function
`I` is differentiable at every `0 < x < 1`.  (The paper differentiates `I⁽³⁾` at `x = 1/2` without
comment; this lemma shows that the differentiability is a consequence of the expansion.) -/
theorem mutualInfo_differentiableAt {σ : Type*} (I : ℝ → ℝ) (a h : σ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hexp : ∀ x, 0 < x → x < 1 → HasSum (fun k => a k * x ^ h k) (Real.exp (2 * I x)))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : DifferentiableAt ℝ I x := by
  have hE : ∀ t : ℝ, t < 0 →
      HasSum (fun k => a k * Real.exp (h k * t)) (Real.exp (2 * I (Real.exp t))) := by
    intro t ht
    have := hexp (Real.exp t) (Real.exp_pos t) (Real.exp_lt_one_iff.2 ht)
    simpa only [← Real.exp_mul, mul_comm t] using this
  -- the series is differentiable at `t₀ = log x < 0`
  have ht₀ : Real.log x < 0 := Real.log_neg hx0 hx1
  have hF : HasDerivAt (fun t => ∑' k, a k * Real.exp (h k * t))
      (∑' k, a k * (h k * Real.exp (h k * Real.log x))) (Real.log x) :=
    LogConvex.hasDerivAt_tsum_exp a h ha (δ := -Real.log x / 2) (by linarith)
      (hE _ (by linarith)).summable (hE _ (by linarith)).summable
  have hFpos : (∑' k, a k * Real.exp (h k * Real.log x)) ≠ 0 := by
    rw [(hE _ ht₀).tsum_eq]; exact (Real.exp_pos _).ne'
  -- hence so is `y ↦ (1/2) log F(log y)` at `x`, and this function agrees with `I` near `x`
  have hG : DifferentiableAt ℝ
      (fun y : ℝ => 1 / 2 * Real.log (∑' k, a k * Real.exp (h k * Real.log y))) x := by
    have h1 : DifferentiableAt ℝ (fun y : ℝ => ∑' k, a k * Real.exp (h k * Real.log y)) x :=
      (hF.comp x (Real.hasDerivAt_log hx0.ne')).differentiableAt
    exact (h1.log hFpos).const_mul _
  refine hG.congr_of_eventuallyEq ?_
  have hnhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hx0 hx1
  filter_upwards [hnhds] with y hy
  have := (hE (Real.log y) (Real.log_neg hy.1 hy.2)).tsum_eq
  rw [this, Real.log_exp, Real.exp_log hy.1]
  ring

/-- Expansion + crossing ⟹ `x I'(x) = 2c/9` at `x = 1/2`, with no differentiability hypothesis
(compare `deriv_log_at_half`). -/
theorem mutualInfo_deriv_log_at_half {σ : Type*} (I : ℝ → ℝ) (c : ℝ) (a h : σ → ℝ)
    (ha : ∀ k, 0 ≤ a k)
    (hexp : ∀ x, 0 < x → x < 1 → HasSum (fun k => a k * x ^ h k) (Real.exp (2 * I x)))
    (hcross : ∀ x, 0 < x → x < 1 → I x - I (1 - x) = 2 * c / 9 * Real.log (x / (1 - x))) :
    (1/2) * deriv I (1/2) = 2 * c / 9 :=
  deriv_log_at_half I c hcross
    (mutualInfo_differentiableAt I a h ha hexp (by norm_num) (by norm_num))

/-- Expansion + crossing ⟹ `∂_{log x} I = 2c/9` at `x = 1/2`: the function `t ↦ I(e^t)` has
derivative `2c/9` at `t = log (1/2)`. -/
theorem mutualInfo_hasDerivAt_log_half {σ : Type*} (I : ℝ → ℝ) (c : ℝ) (a h : σ → ℝ)
    (ha : ∀ k, 0 ≤ a k)
    (hexp : ∀ x, 0 < x → x < 1 → HasSum (fun k => a k * x ^ h k) (Real.exp (2 * I x)))
    (hcross : ∀ x, 0 < x → x < 1 → I x - I (1 - x) = 2 * c / 9 * Real.log (x / (1 - x))) :
    HasDerivAt (fun t => I (Real.exp t)) (2 * c / 9) (Real.log (1/2)) :=
  hasDerivAt_comp_exp_at_log_half I c hcross
    (mutualInfo_differentiableAt I a h ha hexp (by norm_num) (by norm_num))

/-- "`I⁽³⁾(x)` lies above its tangent at `x = 1/2`", in the variable `t = log x`: under the
expansion and crossing hypotheses, the function `φ(t) = I(e^t)` on `t < 0` is differentiable at
`t₀ = log (1/2)` with `φ'(t₀) = 2c/9`, and `φ(t) ≥ φ(t₀) + φ'(t₀) (t - t₀)` for all `t < 0`. -/
theorem mutualInfo_tangent_at_half {σ : Type*} (I : ℝ → ℝ) (c : ℝ) (a h : σ → ℝ)
    (ha : ∀ k, 0 ≤ a k)
    (hexp : ∀ x, 0 < x → x < 1 → HasSum (fun k => a k * x ^ h k) (Real.exp (2 * I x)))
    (hcross : ∀ x, 0 < x → x < 1 → I x - I (1 - x) = 2 * c / 9 * Real.log (x / (1 - x))) :
    HasDerivAt (fun t => I (Real.exp t)) (2 * c / 9) (Real.log (1/2)) ∧
    ∀ t : ℝ, t < 0 →
      I (Real.exp (Real.log (1/2))) + 2 * c / 9 * (t - Real.log (1/2)) ≤ I (Real.exp t) := by
  refine ⟨mutualInfo_hasDerivAt_log_half I c a h ha hexp hcross, fun t ht => ?_⟩
  have := mutualInfo_tangent_bound I c a h ha hexp hcross (Real.exp_pos t)
    (Real.exp_lt_one_iff.2 ht)
  rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp] at this
  rw [Real.exp_log (by norm_num), one_div, Real.log_inv]
  linarith

/-- **Non-vacuity and sharpness.**  For every `c`, the function `I(x) = (2c/9) log x` satisfies
both hypotheses of `mutualInfo_tangent_bound` (a single power, `e^{2I(x)} = x^{4c/9}`, and
crossing), and for it the tangent bound is an equality.  So the hypotheses are consistent and
the constant `2c/9` and the term `log (2x)` in the second line of Eq. (3) cannot be improved
from these two inputs alone. -/
theorem mutualInfo_tangent_bound_sharp (c : ℝ) :
    (∀ x : ℝ, 0 < x → x < 1 →
      HasSum (fun _ : Unit => (1 : ℝ) * x ^ (4 * c / 9)) (Real.exp (2 * (2 * c / 9 * Real.log x))))
    ∧ (∀ x : ℝ, 0 < x → x < 1 →
      2 * c / 9 * Real.log x - 2 * c / 9 * Real.log (1 - x) = 2 * c / 9 * Real.log (x / (1 - x)))
    ∧ ∀ x : ℝ, 0 < x → x < 1 →
      2 * c / 9 * Real.log (1/2) + 2 * c / 9 * Real.log (2 * x) = 2 * c / 9 * Real.log x := by
  refine ⟨fun x hx0 _ => ?_, fun x hx0 hx1 => ?_, fun x hx0 _ => ?_⟩
  · have : (1 : ℝ) * x ^ (4 * c / 9) = Real.exp (2 * (2 * c / 9 * Real.log x)) := by
      rw [one_mul, Real.rpow_def_of_pos hx0]
      congr 1; ring
    rw [this]
    exact hasSum_unique _
  · rw [Real.log_div hx0.ne' (by linarith)]; ring
  · rw [Real.log_mul (by norm_num) hx0.ne', one_div, Real.log_inv]; ring

end ImpurityBound

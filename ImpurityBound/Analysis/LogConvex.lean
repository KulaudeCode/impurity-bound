import Mathlib

/-!
# Log-convexity, the tangent bound at `x = 1/2`, Rényi entropies and cross ratios

This file formalizes the following parts of the paper
*Bulk Entanglement Bounds Quantum Impurity Entropy from Below*.

## The second line of Eq. (3)

The paragraph following Eq. (17) (after "This proves the first line of Eq. (3)") reads:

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
  `convexOn_log_tsum_exp_of_pos` is the variant on the whole domain of convergence, with the
  side conditions (convexity of the domain, positivity of the sum) proved.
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
  `one_sub_crossRatio` : the crossing transformation `x ↦ 1 - x` is the cyclic relabelling;
  `crossRatio_affine`, `crossRatio_mobius` : invariance under affine and Möbius maps.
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
    `S3_crossRatio_value : (√2 - 1/√2)/√2 = 1/2`; `crossRatio_S3_eq` : this configuration is the
    Möbius image of the two unit intervals separated by `√2 - 1`.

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

/-- The domain of convergence of `∑ₖ aₖ e^{hₖ t}` (`aₖ ≥ 0`) is convex. -/
theorem convex_setOf_summable {σ : Type*} (a h : σ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    Convex ℝ {t : ℝ | Summable (fun k => a k * Real.exp (h k * t))} := by
  intro t₁ ht₁ t₂ ht₂ θ μ hθ hμ hθμ
  simp only [smul_eq_mul]
  rcases hθ.eq_or_lt with rfl | hθ'
  · have : μ = 1 := by linarith
    subst this
    simpa using ht₂
  rcases hμ.eq_or_lt with rfl | hμ'
  · have : θ = 1 := by linarith
    subst this
    simpa using ht₁
  exact (tsum_exp_interp_le a h ha hθ' hμ' hθμ ht₁ ht₂).1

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

/-- Variant of `convexOn_log_tsum_exp` without side conditions: a generalised power series with
nonnegative coefficients, not all zero, is log-convex in `log x` on its whole domain of
convergence (which is convex, and on which the sum is automatically positive). -/
theorem convexOn_log_tsum_exp_of_pos {σ : Type*} (a h : σ → ℝ) (ha : ∀ k, 0 ≤ a k)
    {k₀ : σ} (hk₀ : 0 < a k₀) :
    ConvexOn ℝ {t : ℝ | Summable (fun k => a k * Real.exp (h k * t))}
      (fun t => Real.log (∑' k, a k * Real.exp (h k * t))) :=
  convexOn_log_tsum_exp a h ha _ (LogConvex.convex_setOf_summable a h ha) (fun _ ht => ht)
    (fun _ ht => Summable.tsum_pos ht (fun k => mul_nonneg (ha k) (Real.exp_pos _).le) k₀
      (mul_pos hk₀ (Real.exp_pos _)))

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

/-- **Non-vacuity and sharpness.**  For every `c` there are data satisfying both hypotheses of
`mutualInfo_tangent_bound` (the expansion with nonnegative coefficients, and crossing) for which
the tangent bound is an equality for all `0 < x < 1`: take `I(x) = (2c/9) log x`, for which
`e^{2I(x)} = x^{4c/9}` is a single power.  So the hypotheses are consistent, and the slope `2c/9`
and the term `log (2x)` in the second line of Eq. (3) cannot be improved from these two inputs
alone. -/
theorem mutualInfo_tangent_bound_sharp (c : ℝ) :
    ∃ (I : ℝ → ℝ) (a h : Unit → ℝ), (∀ k, 0 ≤ a k) ∧
      (∀ x, 0 < x → x < 1 → HasSum (fun k => a k * x ^ h k) (Real.exp (2 * I x))) ∧
      (∀ x, 0 < x → x < 1 → I x - I (1 - x) = 2 * c / 9 * Real.log (x / (1 - x))) ∧
      ∀ x, 0 < x → x < 1 → I (1/2) + 2 * c / 9 * Real.log (2 * x) = I x := by
  refine ⟨fun x => 2 * c / 9 * Real.log x, fun _ => 1, fun _ => 4 * c / 9,
    fun _ => zero_le_one, fun x hx0 _ => ?_, fun x hx0 hx1 => ?_, fun x hx0 _ => ?_⟩
  · have : (1 : ℝ) * x ^ (4 * c / 9) = Real.exp (2 * (2 * c / 9 * Real.log x)) := by
      rw [one_mul, Real.rpow_def_of_pos hx0]
      congr 1; ring
    simp only [this]
    exact hasSum_unique _
  · simp only
    rw [Real.log_div hx0.ne' (by linarith)]; ring
  · simp only
    rw [Real.log_mul (by norm_num) hx0.ne', one_div, Real.log_inv]; ring

/-! ## Rényi entropies and mutual information: Eqs. (2) and (13) -/

/-- Eq. (2), first line: the Rényi entropy `S⁽ⁿ⁾(A) = (1/(1-n)) log Tr ρ_Aⁿ`, as a function of the
Rényi index `n` and of the trace `t = Tr ρ_Aⁿ`.  (The paper uses `n = 2, 3`; the definition is
meaningful for `n ≠ 1`.) -/
noncomputable def renyiEntropy (n t : ℝ) : ℝ := 1 / (1 - n) * Real.log t

/-- Eq. (2), second line: the Rényi mutual information
`I⁽ⁿ⁾ = S⁽ⁿ⁾(A₁) + S⁽ⁿ⁾(A₂) - S⁽ⁿ⁾(A₁ ∪ A₂)`, as a function of the three traces
`t₁ = Tr ρⁿ_{A₁}`, `t₂ = Tr ρⁿ_{A₂}`, `t₁₂ = Tr ρⁿ_{A₁∪A₂}`. -/
noncomputable def renyiMutualInfo (n t₁ t₂ t₁₂ : ℝ) : ℝ :=
  renyiEntropy n t₁ + renyiEntropy n t₂ - renyiEntropy n t₁₂

/-- At `n = 3`: `S⁽³⁾ = -(1/2) log Tr ρ³`. -/
theorem renyiEntropy_three (t : ℝ) : renyiEntropy 3 t = -(1 / 2) * Real.log t := by
  unfold renyiEntropy; norm_num

/-- At `n = 2`: `S⁽²⁾ = -log Tr ρ²`. -/
theorem renyiEntropy_two (t : ℝ) : renyiEntropy 2 t = -Real.log t := by
  unfold renyiEntropy; norm_num

/-- A pure state (`Tr ρⁿ = 1`) has vanishing Rényi entropy. -/
theorem renyiEntropy_one_right (n : ℝ) : renyiEntropy n 1 = 0 := by
  simp [renyiEntropy]

/-- `I⁽ⁿ⁾ = (1/(n-1)) log [Tr ρⁿ_{A₁∪A₂} / (Tr ρⁿ_{A₁} Tr ρⁿ_{A₂})]` for positive traces. -/
theorem renyiMutualInfo_eq_log {n t₁ t₂ t₁₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₁₂ : 0 < t₁₂) :
    renyiMutualInfo n t₁ t₂ t₁₂ = 1 / (n - 1) * Real.log (t₁₂ / (t₁ * t₂)) := by
  unfold renyiMutualInfo renyiEntropy
  rw [Real.log_div h₁₂.ne' (mul_pos h₁ h₂).ne', Real.log_mul h₁.ne' h₂.ne']
  have : 1 / (1 - n) = -(1 / (n - 1)) := by
    rw [← neg_sub n 1, one_div, one_div, inv_neg]
  rw [this]; ring

/-- Eq. (13) for a general Rényi index `n ≠ 1`:
`Tr ρⁿ_{A₁∪A₂} / (Tr ρⁿ_{A₁} Tr ρⁿ_{A₂}) = e^{(n-1) I⁽ⁿ⁾}`. -/
theorem exp_renyiMutualInfo {n t₁ t₂ t₁₂ : ℝ} (hn : n ≠ 1) (h₁ : 0 < t₁) (h₂ : 0 < t₂)
    (h₁₂ : 0 < t₁₂) :
    Real.exp ((n - 1) * renyiMutualInfo n t₁ t₂ t₁₂) = t₁₂ / (t₁ * t₂) := by
  rw [renyiMutualInfo_eq_log h₁ h₂ h₁₂, ← mul_assoc, mul_one_div_cancel (sub_ne_zero.2 hn),
    one_mul, Real.exp_log (div_pos h₁₂ (mul_pos h₁ h₂))]

/-- **Eq. (13).**  With `I⁽³⁾ = S⁽³⁾(A₁) + S⁽³⁾(A₂) - S⁽³⁾(A₁ ∪ A₂)` as in Eq. (2),
`Tr ρ³_{A₁∪A₂} / (Tr ρ³_{A₁} Tr ρ³_{A₂}) = e^{2 I⁽³⁾}` (for positive traces). -/
theorem trace_ratio_eq_exp_two_mutualInfo {t₁ t₂ t₁₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂)
    (h₁₂ : 0 < t₁₂) :
    t₁₂ / (t₁ * t₂) = Real.exp (2 * renyiMutualInfo 3 t₁ t₂ t₁₂) := by
  have := exp_renyiMutualInfo (n := 3) (by norm_num) h₁ h₂ h₁₂
  rw [← this]; norm_num

/-- The `n = 2` analogue of Eq. (13): `Tr ρ²_{A₁∪A₂} / (Tr ρ²_{A₁} Tr ρ²_{A₂}) = e^{I⁽²⁾}`. -/
theorem trace_ratio_eq_exp_mutualInfo_two {t₁ t₂ t₁₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂)
    (h₁₂ : 0 < t₁₂) :
    t₁₂ / (t₁ * t₂) = Real.exp (renyiMutualInfo 2 t₁ t₂ t₁₂) := by
  have := exp_renyiMutualInfo (n := 2) (by norm_num) h₁ h₂ h₁₂
  rw [← this]; norm_num

/-- "The ultraviolet divergences at the interval endpoints cancel in `I⁽ⁿ⁾(x)`": if the trace of
each interval is rescaled by a (cutoff-dependent) factor, `t₁ ↦ ε₁ t₁`, `t₂ ↦ ε₂ t₂`, and the
trace of the union by the product `ε₁ ε₂`, the mutual information is unchanged. -/
theorem renyiMutualInfo_rescale (n : ℝ) {t₁ t₂ t₁₂ ε₁ ε₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂)
    (h₁₂ : 0 < t₁₂) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    renyiMutualInfo n (ε₁ * t₁) (ε₂ * t₂) (ε₁ * ε₂ * t₁₂) = renyiMutualInfo n t₁ t₂ t₁₂ := by
  rw [renyiMutualInfo_eq_log (mul_pos hε₁ h₁) (mul_pos hε₂ h₂) (mul_pos (mul_pos hε₁ hε₂) h₁₂),
    renyiMutualInfo_eq_log h₁ h₂ h₁₂]
  congr 2
  field_simp

/-! ## Cross ratios -/

/-- The cross ratio `x = (x₂-x₁)(x₄-x₃) / ((x₃-x₁)(x₄-x₂))` of two disjoint intervals
`A₁ = [x₁, x₂]`, `A₂ = [x₃, x₄]` (the display before Eq. (2)). -/
noncomputable def crossRatio (x₁ x₂ x₃ x₄ : ℝ) : ℝ :=
  (x₂ - x₁) * (x₄ - x₃) / ((x₃ - x₁) * (x₄ - x₂))

/-- For `x₁ < x₂ < x₃ < x₄` the cross ratio is positive. -/
theorem crossRatio_pos {x₁ x₂ x₃ x₄ : ℝ} (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) (h₃₄ : x₃ < x₄) :
    0 < crossRatio x₁ x₂ x₃ x₄ := by
  unfold crossRatio
  have h1 : 0 < x₂ - x₁ := by linarith
  have h2 : 0 < x₄ - x₃ := by linarith
  have h3 : 0 < x₃ - x₁ := by linarith
  have h4 : 0 < x₄ - x₂ := by linarith
  positivity

/-- The crossing transformation `x ↦ 1 - x` is the cyclic relabelling of the four points:
`1 - x = (x₃-x₂)(x₁-x₄) / ((x₄-x₂)(x₁-x₃)) = (x₃-x₂)(x₄-x₁) / ((x₃-x₁)(x₄-x₂))`. -/
theorem one_sub_crossRatio {x₁ x₂ x₃ x₄ : ℝ} (h₁₃ : x₁ ≠ x₃) (h₂₄ : x₂ ≠ x₄) :
    1 - crossRatio x₁ x₂ x₃ x₄ = crossRatio x₂ x₃ x₄ x₁ := by
  unfold crossRatio
  have h3 : x₃ - x₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h₁₃)
  have h4 : x₄ - x₂ ≠ 0 := sub_ne_zero.2 (Ne.symm h₂₄)
  have h5 : x₁ - x₃ ≠ 0 := sub_ne_zero.2 h₁₃
  field_simp
  ring

/-- For `x₁ < x₂ < x₃ < x₄` the cross ratio is less than one.  Together with `crossRatio_pos`
this is the range `0 < x < 1` of Eq. (3). -/
theorem crossRatio_lt_one {x₁ x₂ x₃ x₄ : ℝ} (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) (h₃₄ : x₃ < x₄) :
    crossRatio x₁ x₂ x₃ x₄ < 1 := by
  unfold crossRatio
  have h3 : 0 < x₃ - x₁ := by linarith
  have h4 : 0 < x₄ - x₂ := by linarith
  rw [div_lt_one (mul_pos h3 h4)]
  nlinarith [mul_pos (show 0 < x₃ - x₂ by linarith) (show 0 < x₄ - x₁ by linarith)]

/-- The cross ratio is invariant under affine maps `x ↦ a x + b`, `a ≠ 0`. -/
theorem crossRatio_affine {a : ℝ} (ha : a ≠ 0) (b x₁ x₂ x₃ x₄ : ℝ) :
    crossRatio (a * x₁ + b) (a * x₂ + b) (a * x₃ + b) (a * x₄ + b) = crossRatio x₁ x₂ x₃ x₄ := by
  unfold crossRatio
  have e : (a * x₂ + b - (a * x₁ + b)) * (a * x₄ + b - (a * x₃ + b)) /
      ((a * x₃ + b - (a * x₁ + b)) * (a * x₄ + b - (a * x₂ + b)))
      = (a * a) * ((x₂ - x₁) * (x₄ - x₃)) / ((a * a) * ((x₃ - x₁) * (x₄ - x₂))) := by
    congr 1 <;> ring
  rw [e, mul_div_mul_left _ _ (mul_ne_zero ha ha)]

/-- The cross ratio is invariant under Möbius maps `x ↦ (αx + β)/(γx + δ)`, `αδ - βγ ≠ 0`
(at points where the denominator does not vanish). -/
theorem crossRatio_mobius {α β γ δ : ℝ} (hdet : α * δ - β * γ ≠ 0) {x₁ x₂ x₃ x₄ : ℝ}
    (h₁ : γ * x₁ + δ ≠ 0) (h₂ : γ * x₂ + δ ≠ 0) (h₃ : γ * x₃ + δ ≠ 0) (h₄ : γ * x₄ + δ ≠ 0) :
    crossRatio ((α * x₁ + β) / (γ * x₁ + δ)) ((α * x₂ + β) / (γ * x₂ + δ))
      ((α * x₃ + β) / (γ * x₃ + δ)) ((α * x₄ + β) / (γ * x₄ + δ)) = crossRatio x₁ x₂ x₃ x₄ := by
  have key : ∀ x y : ℝ, γ * x + δ ≠ 0 → γ * y + δ ≠ 0 →
      (α * y + β) / (γ * y + δ) - (α * x + β) / (γ * x + δ)
        = (α * δ - β * γ) * (y - x) / ((γ * x + δ) * (γ * y + δ)) := by
    intro x y hx hy
    rw [div_sub_div _ _ hy hx, div_eq_div_iff (mul_ne_zero hy hx) (mul_ne_zero hx hy)]
    ring
  unfold crossRatio
  rw [key x₁ x₂ h₁ h₂, key x₃ x₄ h₃ h₄, key x₁ x₃ h₁ h₃, key x₂ x₄ h₂ h₄]
  set K : ℝ := (α * δ - β * γ) ^ 2 / ((γ * x₁ + δ) * (γ * x₂ + δ) * (γ * x₃ + δ) * (γ * x₄ + δ))
    with hK
  have hK0 : K ≠ 0 := by
    rw [hK]
    exact div_ne_zero (pow_ne_zero 2 hdet) (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) h₄)
  have e1 : (α * δ - β * γ) * (x₂ - x₁) / ((γ * x₁ + δ) * (γ * x₂ + δ)) *
      ((α * δ - β * γ) * (x₄ - x₃) / ((γ * x₃ + δ) * (γ * x₄ + δ)))
      = K * ((x₂ - x₁) * (x₄ - x₃)) := by
    rw [hK]; field_simp
  have e2 : (α * δ - β * γ) * (x₃ - x₁) / ((γ * x₁ + δ) * (γ * x₃ + δ)) *
      ((α * δ - β * γ) * (x₄ - x₂) / ((γ * x₂ + δ) * (γ * x₄ + δ)))
      = K * ((x₃ - x₁) * (x₄ - x₂)) := by
    rw [hK]; field_simp
  rw [e1, e2, mul_div_mul_left _ _ hK0]

/-- Two equal intervals of length `L`, separated by `s` times their length, have cross ratio
`1/(1+s)²`. -/
theorem crossRatio_equal_intervals (a : ℝ) {L : ℝ} (s : ℝ) (hL : L ≠ 0) :
    crossRatio a (a + L) (a + L + s * L) (a + L + s * L + L) = 1 / (1 + s) ^ 2 := by
  unfold crossRatio
  have e : (a + L - a) * (a + L + s * L + L - (a + L + s * L)) /
      ((a + L + s * L - a) * (a + L + s * L + L - (a + L)))
      = (L * L) * 1 / ((L * L) * (1 + s) ^ 2) := by
    congr 1 <;> ring
  rw [e, mul_div_mul_left _ _ (mul_ne_zero hL hL)]

/-- "The first line [of Eq. (3)] uses two equal intervals separated by `(√2 - 1)` times their
length": such intervals have cross ratio `1/2`. -/
theorem crossRatio_equal_intervals_sqrt_two (a : ℝ) {L : ℝ} (hL : L ≠ 0) :
    crossRatio a (a + L) (a + L + (√2 - 1) * L) (a + L + (√2 - 1) * L + L) = 1 / 2 := by
  rw [crossRatio_equal_intervals a (√2 - 1) hL]
  have : (1 + (√2 - 1)) ^ 2 = 2 := by
    rw [add_sub_cancel]; exact Real.sq_sqrt (by norm_num)
  rw [this]

/-- Two unit intervals `[0, 1]` and `[√2, √2 + 1]`, separated by `√2 - 1`, have cross ratio
`1/2`. -/
theorem crossRatio_unit_intervals : crossRatio 0 1 √2 (√2 + 1) = 1 / 2 := by
  have := crossRatio_equal_intervals_sqrt_two 0 (one_ne_zero (α := ℝ))
  convert this using 2 <;> ring

/-- Conversely, among equal intervals with separation `s ≥ 0` times their length, the cross ratio
is `1/2` only for `s = √2 - 1`. -/
theorem crossRatio_equal_intervals_eq_half_iff (a : ℝ) {L s : ℝ} (hL : L ≠ 0) (hs : 0 ≤ s) :
    crossRatio a (a + L) (a + L + s * L) (a + L + s * L + L) = 1 / 2 ↔ s = √2 - 1 := by
  rw [crossRatio_equal_intervals a s hL]
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hpos : 0 < 1 + s := by linarith
  constructor
  · intro h
    have h' : (1 + s) ^ 2 = 2 := by
      have := congrArg (fun y : ℝ => y⁻¹) h
      simpa using this
    have : 1 + s = √2 := by
      rw [← h', Real.sqrt_sq hpos.le]
    linarith
  · rintro rfl
    rw [add_sub_cancel, Real.sq_sqrt h2]

/-- As the first endpoint is sent to `-∞`, the cross ratio tends to `(x₄ - x₃)/(x₄ - x₂)`. -/
theorem tendsto_crossRatio_atBot (x₂ x₃ x₄ : ℝ) :
    Tendsto (fun x₁ => crossRatio x₁ x₂ x₃ x₄) atBot (𝓝 ((x₄ - x₃) / (x₄ - x₂))) := by
  have h1 : Tendsto (fun x₁ : ℝ => x₃ - x₁) atBot atTop :=
    tendsto_atTop_add_const_left _ x₃ tendsto_neg_atBot_atTop |>.congr (fun x => by ring)
  have h2 : Tendsto (fun x₁ : ℝ => (x₂ - x₃) / (x₃ - x₁)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 : Tendsto (fun x₁ : ℝ => (1 + (x₂ - x₃) / (x₃ - x₁)) * ((x₄ - x₃) / (x₄ - x₂))) atBot
      (𝓝 ((1 + 0) * ((x₄ - x₃) / (x₄ - x₂)))) :=
    (tendsto_const_nhds.add h2).mul tendsto_const_nhds
  rw [add_zero, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_lt_atBot x₃] with x₁ hx
  have : x₃ - x₁ ≠ 0 := by linarith [sub_pos.2 hx]
  unfold crossRatio
  rw [mul_div_mul_comm]
  congr 1
  field_simp
  ring

/-- As the first endpoint is sent to `+∞`, the cross ratio tends to `(x₄ - x₃)/(x₄ - x₂)`. -/
theorem tendsto_crossRatio_atTop (x₂ x₃ x₄ : ℝ) :
    Tendsto (fun x₁ => crossRatio x₁ x₂ x₃ x₄) atTop (𝓝 ((x₄ - x₃) / (x₄ - x₂))) := by
  have h1 : Tendsto (fun x₁ : ℝ => x₁ - x₃) atTop atTop :=
    tendsto_atTop_add_const_right _ (-x₃) tendsto_id |>.congr (fun x => by simp [sub_eq_add_neg])
  have h2 : Tendsto (fun x₁ : ℝ => (x₃ - x₂) / (x₁ - x₃)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 : Tendsto (fun x₁ : ℝ => (1 + (x₃ - x₂) / (x₁ - x₃)) * ((x₄ - x₃) / (x₄ - x₂))) atTop
      (𝓝 ((1 + 0) * ((x₄ - x₃) / (x₄ - x₂)))) :=
    (tendsto_const_nhds.add h2).mul tendsto_const_nhds
  rw [add_zero, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop x₃] with x₁ hx
  have h4 : x₁ - x₃ ≠ 0 := by linarith [sub_pos.2 hx]
  have h5 : x₃ - x₁ ≠ 0 := by linarith [sub_pos.2 hx]
  unfold crossRatio
  rw [mul_div_mul_comm]
  congr 1
  field_simp
  ring

/-- The cross ratio with first endpoint at the point at infinity of the real line:
as `|x₁| → ∞`, the cross ratio tends to `(x₄ - x₃)/(x₄ - x₂)`. -/
theorem tendsto_crossRatio_cobounded (x₂ x₃ x₄ : ℝ) :
    Tendsto (fun x₁ => crossRatio x₁ x₂ x₃ x₄) (cobounded ℝ) (𝓝 ((x₄ - x₃) / (x₄ - x₂))) := by
  rw [Metric.cobounded_eq_cocompact, cocompact_eq_atBot_atTop]
  exact (tendsto_crossRatio_atBot x₂ x₃ x₄).sup (tendsto_crossRatio_atTop x₂ x₃ x₄)

/-! ## The configuration of Sec. S3 -/

/-- The value of the cross ratio of the pairs `(∞, 0)` and `(1/√2, √2)` of Sec. S3:
`(√2 - 1/√2)/√2 = 1/2`. -/
theorem S3_crossRatio_value : (√2 - 1 / √2) / √2 = 1 / 2 := by
  have h : √2 ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith

/-- Sec. S3: "the two pairs `(∞, 0)` and `(1/√2, √2)` have cross ratio `1/2`": the limit
`x₁ → -∞` of the cross ratio of `(x₁, 0, 1/√2, √2)` is `1/2`. -/
theorem tendsto_crossRatio_S3_atBot :
    Tendsto (fun x₁ => crossRatio x₁ 0 (1 / √2) √2) atBot (𝓝 (1 / 2)) := by
  have := tendsto_crossRatio_atBot 0 (1 / √2) √2
  rwa [sub_zero, S3_crossRatio_value] at this

/-- The same limit as `x₁ → +∞`. -/
theorem tendsto_crossRatio_S3_atTop :
    Tendsto (fun x₁ => crossRatio x₁ 0 (1 / √2) √2) atTop (𝓝 (1 / 2)) := by
  have := tendsto_crossRatio_atTop 0 (1 / √2) √2
  rwa [sub_zero, S3_crossRatio_value] at this

/-- Sec. S3: "the two pairs `(∞, 0)` and `(1/√2, √2)` have cross ratio `1/2`", with `∞` the point
at infinity of the real line (`|x₁| → ∞`). -/
theorem tendsto_crossRatio_S3 :
    Tendsto (fun x₁ => crossRatio x₁ 0 (1 / √2) √2) (cobounded ℝ) (𝓝 (1 / 2)) := by
  have := tendsto_crossRatio_cobounded 0 (1 / √2) √2
  rwa [sub_zero, S3_crossRatio_value] at this

/-- The Sec. S3 configuration is Möbius equivalent to the two unit intervals `[0, 1]`,
`[√2, √2 + 1]` separated by `√2 - 1` (the configuration used for the first line of Eq. (3)): the
Möbius map `x ↦ (√2 + 1)(x - 1)/x` sends `0, 1, √2, √2 + 1` to `∞, 0, 1/√2, √2`, and it preserves
the cross ratio. -/
theorem crossRatio_S3_eq {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    crossRatio ((√2 + 1) * (x₁ - 1) / x₁) 0 (1 / √2) √2 = crossRatio x₁ 1 √2 (√2 + 1) := by
  have h : √2 ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : √2 + 1 ≠ 0 := by positivity
  have hm := crossRatio_mobius (α := √2 + 1) (β := -(√2 + 1)) (γ := 1) (δ := 0)
    (x₁ := x₁) (x₂ := 1) (x₃ := √2) (x₄ := √2 + 1)
    (by simpa using h3) (by simpa using hx₁) (by simp) (by simp) (by simpa using h3)
  rw [← hm]
  have e1 : ((√2 + 1) * x₁ + -(√2 + 1)) / (1 * x₁ + 0) = (√2 + 1) * (x₁ - 1) / x₁ := by
    congr 1 <;> ring
  have e2 : ((√2 + 1) * 1 + -(√2 + 1)) / (1 * 1 + 0) = 0 := by simp
  have e3 : ((√2 + 1) * √2 + -(√2 + 1)) / (1 * √2 + 0) = 1 / √2 := by
    field_simp; nlinarith
  have e4 : ((√2 + 1) * (√2 + 1) + -(√2 + 1)) / (1 * (√2 + 1) + 0) = √2 := by
    field_simp; ring
  rw [e1, e2, e3, e4]

/-- Reflection in the circle `|w - √2| = 1` (the boundary of the disk of Sec. S3):
`w ↦ √2 + 1/(conj w - √2)`.  (At the centre `w = √2`, whose true image is `∞`, the Lean value is
`√2` by the convention `1/0 = 0`.) -/
noncomputable def circleReflection (w : ℂ) : ℂ :=
  ((√2 : ℝ) : ℂ) + 1 / (conj w - ((√2 : ℝ) : ℂ))

/-- The reflection maps the branch point `0` to `1/√2`. -/
theorem circleReflection_zero : circleReflection 0 = ((1 / √2 : ℝ) : ℂ) := by
  have h : (√2 : ℝ) ≠ 0 := by positivity
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold circleReflection
  rw [map_zero, zero_sub, ← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_div,
    ← Complex.ofReal_add]
  congr 1
  field_simp
  nlinarith

/-- "The cap coordinate `ζ = w - √2` makes this reflection `ζ ↦ 1/ζ̄`." -/
theorem circleReflection_add_sqrt_two (ζ : ℂ) :
    circleReflection (ζ + ((√2 : ℝ) : ℂ)) - ((√2 : ℝ) : ℂ) = 1 / conj ζ := by
  unfold circleReflection
  rw [map_add, Complex.conj_ofReal]
  ring

/-- The same statement written with `w`: `R(w) - √2 = 1 / conj (w - √2)`. -/
theorem circleReflection_sub_sqrt_two (w : ℂ) :
    circleReflection w - ((√2 : ℝ) : ℂ) = 1 / conj (w - ((√2 : ℝ) : ℂ)) := by
  have := circleReflection_add_sqrt_two (w - ((√2 : ℝ) : ℂ))
  rwa [sub_add_cancel] at this

/-- `|R(w) - √2| = 1/|w - √2|`: the map is an inversion in the circle `|w - √2| = 1`. -/
theorem norm_circleReflection_sub (w : ℂ) :
    ‖circleReflection w - ((√2 : ℝ) : ℂ)‖ = 1 / ‖w - ((√2 : ℝ) : ℂ)‖ := by
  rw [circleReflection_sub_sqrt_two, norm_div, norm_one, RCLike.norm_conj]

/-- The reflection fixes the circle `|w - √2| = 1` pointwise. -/
theorem circleReflection_of_norm_eq_one {w : ℂ} (hw : ‖w - ((√2 : ℝ) : ℂ)‖ = 1) :
    circleReflection w = w := by
  have h := circleReflection_sub_sqrt_two w
  have h1 : (w - ((√2 : ℝ) : ℂ)) * conj (w - ((√2 : ℝ) : ℂ)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num
  have h0 : conj (w - ((√2 : ℝ) : ℂ)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have h2 : circleReflection w - ((√2 : ℝ) : ℂ) = w - ((√2 : ℝ) : ℂ) := by
    rw [h, eq_comm, eq_div_iff h0, h1]
  exact sub_left_injective h2

/-- The reflection is an involution.  (For `w ≠ √2` this is the geometric statement; at the centre
`w = √2` it holds by the convention `1/0 = 0`.) -/
theorem circleReflection_circleReflection (w : ℂ) :
    circleReflection (circleReflection w) = w := by
  have h1 := circleReflection_sub_sqrt_two (circleReflection w)
  rw [circleReflection_sub_sqrt_two w, map_div₀, map_one, Complex.conj_conj, one_div_one_div] at h1
  exact sub_left_injective h1

/-- The reflection maps the exterior of the closed disk into the open disk `|w - √2| < 1`. -/
theorem norm_circleReflection_sub_lt_one {w : ℂ} (hw : 1 < ‖w - ((√2 : ℝ) : ℂ)‖) :
    ‖circleReflection w - ((√2 : ℝ) : ℂ)‖ < 1 := by
  rw [norm_circleReflection_sub, div_lt_one (by linarith)]
  exact hw

/-- The branch point `0` lies strictly outside the closed disk `|w - √2| ≤ 1`: `|0 - √2| > 1`. -/
theorem one_lt_norm_zero_sub_sqrt_two : 1 < ‖(0 : ℂ) - ((√2 : ℝ) : ℂ)‖ := by
  rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- "[The disk `|w - √2| < 1`] contains neither branch point": `0` is outside the disk (the other
branch point `∞` is outside any disk). -/
theorem zero_notMem_capDisk : (0 : ℂ) ∉ Metric.ball (((√2 : ℝ) : ℂ)) 1 := by
  rw [Metric.mem_ball, dist_eq_norm, not_lt]
  exact one_lt_norm_zero_sub_sqrt_two.le

/-- The image `1/√2` of the branch point `0` lies inside the disk `|w - √2| < 1`. -/
theorem circleReflection_zero_mem_capDisk :
    circleReflection 0 ∈ Metric.ball (((√2 : ℝ) : ℂ)) 1 := by
  rw [Metric.mem_ball, dist_eq_norm]
  exact norm_circleReflection_sub_lt_one one_lt_norm_zero_sub_sqrt_two

/-- The reflection maps the branch point `∞` to `√2` (the centre of the disk):
`R(w) → √2` as `|w| → ∞`. -/
theorem tendsto_circleReflection_cobounded :
    Tendsto circleReflection (cobounded ℂ) (𝓝 ((√2 : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun w : ℂ => ‖conj w - ((√2 : ℝ) : ℂ)‖) (cobounded ℂ) atTop := by
    have h : Tendsto (fun w : ℂ => ‖w‖ - ‖((√2 : ℝ) : ℂ)‖) (cobounded ℂ) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
    refine tendsto_atTop_mono (fun w => ?_) h
    have := norm_sub_norm_le (conj w) ((√2 : ℝ) : ℂ)
    rwa [RCLike.norm_conj] at this
  have h2 : Tendsto (fun w : ℂ => (conj w - ((√2 : ℝ) : ℂ))⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 h1)
  have h3 := (tendsto_const_nhds (x := ((√2 : ℝ) : ℂ))).add h2
  rw [add_zero] at h3
  refine h3.congr (fun w => ?_)
  unfold circleReflection
  rw [one_div]

end ImpurityBound

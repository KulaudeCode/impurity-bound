import Mathlib
import ImpurityBound.Core.Complements

/-!
# The Discussion section, and four remarks of the main text

This file formalizes statements of the paper
*Bulk Entanglement Bounds Quantum Impurity Entropy from Below*
that the final audit of the formalization found neither proved nor disclosed.  Everything is a
consequence of the hypotheses of `Core/Setup.lean` (through `Core/MainBound.lean`,
`Core/LowTemperature.lean`, `Core/Complements.lean`); where the paper uses a further physical
input (folding, additivity of `I⁽³⁾` for product vacua), it is an explicit hypothesis of the
theorem.

## (a) The Discussion (page 5)

> "Folding a homogeneous wire in this class at a point impurity gives the product of the CFT with
> its orientation reverse on a half-line [17].  The clean wire folds to a boundary of unit
> degeneracy, so the impurity entropy relative to the clean wire is `s_imp(T) = s_B(T)` in the
> folded theory.  Both `c` and `I⁽³⁾(x)` double under folding.  In terms of the original wire,
> `s_imp(T) ≥ -2[I⁽³⁾(1/2) + c]`."

* `BoundaryFlow.folded_wire_bound` — the folded theory is a bulk theory `𝒞f`; the folding inputs
  are the hypotheses `𝒞f.c = 2c`, `𝒞f.I3 = 2 I⁽³⁾(1/2)` and "the clean wire is a boundary `F₀` of
  `𝒞f` with `z_B(β) = 1 · e^{-βe}`".  Conclusion: `s_imp(T) := s_B(T) - s_B^clean(T) = s_B(T)`
  and `s_imp(T) ≥ -2[I⁽³⁾(1/2) + c]`.
  Variants: `folded_wire_bound_s0` (residual entropy), `folded_wire_bound_cross_ratio` (second
  line of Eq. (3), with the twist data of the original wire), and the auxiliary facts
  `sB_eq_zero_of_unit_degeneracy`, `s0_of_conformal_shift`, `s0_eq_zero_of_unit_degeneracy`.

> "Equation (3) also constrains families of bulk theories.  If their central charges stay
> bounded, `s_B(0) → -∞` requires `I⁽³⁾(x) → ∞` at every fixed cross ratio."

* `tendsto_I3fun_atTop_of_tendsto_s0_atBot` — for a family of bulk theories with boundary flows,
  indexed by any type and along any filter: if the central charges are eventually bounded and
  `s_B(0) → -∞`, then `I⁽³⁾(x) → +∞` for every fixed `0 < x < 1`.  The quantitative statements
  behind it are `I3fun_ge_of_s0` and `I3fun_ge_of_s0_of_c_le`; variants:
  `tendsto_I3_atTop_of_tendsto_s0_atBot` (`x = 1/2`, no twist data needed) and
  `tendsto_I3fun_atTop_of_tendsto_sB_atBot` (entropies at finite temperatures).

## (b) Long strips project onto the vacuum (page 2)

> "At fixed `β`, propagation over a long strip projects onto the bulk vacuum.  Its amplitude
> `z_B(β) = ⟨0|B_β⟩` is the boundary partition function."
> "The limit `u → ∞` projects onto the vacuum but makes the Casimir term in Eq. (10) diverge."

* `BoundaryFlow.tendsto_a0_atTop` — `a₀(u) → 1` as `u → ∞`, for every `β > 0`; from Eq. (7)
  (`a0_inv_sq_eq_Zstrip_ratio`) and Eq. (19) (`a0_inv_sq_sub_one_le`: the rate is
  `e^{-2π(u-1)Δ₁}`; `a0_inv_sq_sub_one_le_uniform`: with a prefactor uniform in `B` and `T`).
* `tendsto_ψt_atTop`, `tendsto_normalized_ψt_atTop` — the same statement for vectors:
  `e^{-πuD}|B_β⟩ → z_B(β)|0⟩` and `|ψ_u⟩ → |0⟩` in norm
  (`norm_sq_ψt_sub_vac`, `inner_vac_normalized_ψt`, `norm_normalized_ψt`).
* `tendsto_Zstrip_div_atTop` — `e^{-πcL/(6β)} Z(L, β) → z_B(β)²` as `L → ∞`
  (`tendsto_norm_sq_ψt_atTop`, `tendsto_norm_ψt_atTop`).
* `tendsto_eq10_rhs_atBot` — for `c > 0` the right-hand side `log a₀(u) - πcu/12` of Eq. (10)
  tends to `-∞` as `u → ∞`.  (For `c = 0` the Casimir term vanishes identically, so the
  hypothesis `0 < c` is needed for the sentence of the paper.)

## (c) The twist-field dimension (page 4)

> "The coefficient `2c/9` is the scaling dimension of the three-cycle twist field."

* `twistFieldDim c n = (c/12)(n - 1/n)` is the scaling dimension of the `n`-cycle twist field;
  `twistFieldDim_three : twistFieldDim c 3 = 2c/9`.  `TwistData.crossing_twistFieldDim` and
  `TwistData.tangent_bound_twistFieldDim` restate the crossing relation and the tangent bound
  with this coefficient.

## (d) Product theories (page 2)

> "To see where the scalar gap condition of Ref. [6] fails, add a second compact boson of fixed
> radius and boundary condition.  The product theory has `c = 2` […].  Since `I⁽³⁾(1/2)` is
> additive for the product vacuum, the second boson shifts the lower bound by a constant
> throughout the flow."

* `BoundaryFlow.product_theory_bound` — additivity is a hypothesis: for a bulk theory with
  `c = c₁ + c₂` and `I⁽³⁾(1/2) = I₁ + I₂`, the lower bound of Eq. (3) is the bound `-I₁ - c₁` of
  the first factor shifted by the constant `I₂ + c₂`, at every temperature
  (`product_theory_bound_s0`, `product_theory_bound_two_bosons`).  The arithmetic remark on the
  scalar gap, `1/(2R²) ≤ (c-1)/12` for `R ≥ √6`, is `CompactBoson.product_theory_gap`.

## (e) Finiteness of the residual entropy without the numerical estimate (S4) (page 3)

> "At any fixed `u`, the pressure estimate (12) therefore bounds the exponent uniformly in `B`
> and `T`.  Together with Eqs. (10) and (14), this already excludes an infinite entropy loss."

* `BoundaryFlow.exists_residual_entropy_of_aspect_ratio` (also available as
  `ImpurityBound.exists_residual_entropy_of_aspect_ratio`) — for every aspect ratio `u > 0` the
  residual entropy `s_B(0) = lim_{T ↓ 0} s_B(T)` exists, is finite and is `≥ -I⁽³⁾(1/2) - c K(u)`,
  together with all the conclusions of Eq. (18).  The proof is `residual_entropy`
  (`Thermo/Abstract.lean`) with `m = -I⁽³⁾(1/2) - c K(u)` and `BoundaryFlow.sB_ge_of_aspect_ratio`
  (`Core/Complements.lean`).
  `tendsto_sB_of_aspect_ratio` identifies the limit with `F.s0`, and
  `entropy_loss_finite_of_aspect_ratio` is the finite entropy loss.

  **Independence of the estimate (S4).**  These theorems do not depend on
  `BoundaryFlow.main_bound`, `BoundaryFlow.eq17`, `BoundaryFlow.neg_log_a0_le`,
  `BoundaryFlow.lowT_residual`, `BoundaryFlow.tendsto_sB`, `BoundaryFlow.s0_ge`, nor on the
  numerical estimate `35π/288 + 5λℓ/24 < 1` of Eq. (S4) (`Geometry.coefficient_lt`,
  `Geometry.coefficient_lt_one`).  This was checked by a walk through the transitive closure of
  the constants used by the proof terms (a scratch script, not part of the library; as a positive
  control the same walk does find `BoundaryFlow.main_bound` below
  `BoundaryFlow.s0_ge_of_aspect_ratio`, whose proof goes through `BoundaryFlow.tendsto_sB`).
  What *is* used of `Geometry/Constants.lean`: the definitions of the constants `ℓ`, `λ` of
  Eq. (S3), which occur in the hypotheses `BulkCFT.P_vac` and `BoundaryFlow.mobius` themselves,
  and their positivity (`Geometry.ellStar_pos`, `Geometry.lamStar_pos`, proved there from
  elementary enclosures of the defining expressions such as `cosh ℓ > 1`).
-/

open scoped InnerProductSpace ContDiff ComplexConjugate
open Real Filter Topology MeasureTheory

namespace ImpurityBound

/-! ### (a) Discussion: folding a wire at a point impurity -/

namespace BoundaryFlow

variable {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞)

/-- "At a conformal boundary `B`, `s_B = log g_B`" (page 1), for the residual entropy and with an
arbitrary boundary energy: if `z_B(β) = g e^{-βe}` for all `β > 0`, then `s_B(0) = log g`.
(Used for "The clean wire folds to a boundary of unit degeneracy".) -/
theorem s0_of_conformal_shift {g e : ℝ}
    (hg : ∀ β : ℝ, 0 < β → F.zB β = g * Real.exp (-(β * e))) : F.s0 = Real.log g := by
  have h : Tendsto F.sB (𝓝[>] 0) (𝓝 (Real.log g)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact (F.sB_of_conformal_shift hg hT).symm
  exact tendsto_nhds_unique F.tendsto_sB h

/-- "The clean wire folds to a boundary of unit degeneracy": a boundary with
`z_B(β) = 1 · e^{-βe}` (unit degeneracy, arbitrary boundary energy `e`) has vanishing boundary
entropy at every temperature. -/
theorem sB_eq_zero_of_unit_degeneracy {e : ℝ}
    (hclean : ∀ β : ℝ, 0 < β → F.zB β = 1 * Real.exp (-(β * e))) {T : ℝ} (hT : 0 < T) :
    F.sB T = 0 := by
  rw [F.sB_of_conformal_shift hclean hT, Real.log_one]

/-- "The clean wire folds to a boundary of unit degeneracy": such a boundary has vanishing
residual entropy. -/
theorem s0_eq_zero_of_unit_degeneracy {e : ℝ}
    (hclean : ∀ β : ℝ, 0 < β → F.zB β = 1 * Real.exp (-(β * e))) : F.s0 = 0 := by
  rw [F.s0_of_conformal_shift hclean, Real.log_one]

/-- **Discussion, folding.**

"Folding a homogeneous wire in this class at a point impurity gives the product of the CFT with
its orientation reverse on a half-line [17].  The clean wire folds to a boundary of unit
degeneracy, so the impurity entropy relative to the clean wire is `s_imp(T) = s_B(T)` in the
folded theory.  Both `c` and `I⁽³⁾(x)` double under folding.  In terms of the original wire,
`s_imp(T) ≥ -2[I⁽³⁾(1/2) + c]`."

`𝒞f` is the folded theory, `F` the folded impurity and `F₀` the folded clean wire, both boundary
flows of `𝒞f`.  The inputs from folding are hypotheses: `c` and `I⁽³⁾(1/2)` double (`hc`, `hI`,
where `c`, `I3` are the data of the original wire), and the clean wire has unit degeneracy,
`z_B(β) = 1 · e^{-βe}` with an arbitrary boundary energy `e` (`hclean`).  Then the impurity
entropy relative to the clean wire, `s_imp(T) = s_B(T) - s_B^clean(T)`, equals `s_B(T)` and obeys
`s_imp(T) ≥ -2[I⁽³⁾(1/2) + c]` at every temperature.

(The hypotheses are jointly satisfiable: for instance `Model.freeBosonFlow` is a boundary of unit
degeneracy, `Model.zB_freeBoson`.) -/
theorem folded_wire_bound {𝒞f : BulkCFT} (F F₀ : BoundaryFlow 𝒞f) {c I3 e : ℝ}
    (hc : 𝒞f.c = 2 * c) (hI : 𝒞f.I3 = 2 * I3)
    (hclean : ∀ β : ℝ, 0 < β → F₀.zB β = 1 * Real.exp (-(β * e))) {T : ℝ} (hT : 0 < T) :
    F.sB T - F₀.sB T = F.sB T ∧ -2 * (I3 + c) ≤ F.sB T - F₀.sB T := by
  have h0 : F₀.sB T = 0 := F₀.sB_eq_zero_of_unit_degeneracy hclean hT
  have h := F.main_bound hT
  rw [hc, hI] at h
  refine ⟨by rw [h0, sub_zero], ?_⟩
  rw [h0, sub_zero]
  linarith

/-- **Discussion, folding, at zero temperature.**  "In terms of the original wire,
`s_imp(T) ≥ -2[I⁽³⁾(1/2) + c]`", for the residual impurity entropy
`s_imp(0) = s_B(0) - s_B^clean(0)`: under the hypotheses of `folded_wire_bound`,
`s_imp(0) = s_B(0) ≥ -2[I⁽³⁾(1/2) + c]`. -/
theorem folded_wire_bound_s0 {𝒞f : BulkCFT} (F F₀ : BoundaryFlow 𝒞f) {c I3 e : ℝ}
    (hc : 𝒞f.c = 2 * c) (hI : 𝒞f.I3 = 2 * I3)
    (hclean : ∀ β : ℝ, 0 < β → F₀.zB β = 1 * Real.exp (-(β * e))) :
    F.s0 - F₀.s0 = F.s0 ∧ -2 * (I3 + c) ≤ F.s0 - F₀.s0 := by
  have h0 : F₀.s0 = 0 := F₀.s0_eq_zero_of_unit_degeneracy hclean
  have h := F.s0_ge
  rw [hc, hI] at h
  refine ⟨by rw [h0, sub_zero], ?_⟩
  rw [h0, sub_zero]
  linarith

/-- **Discussion, folding, at a general cross ratio.**  "Both `c` and `I⁽³⁾(x)` double under
folding.  In terms of the original wire, `s_imp(T) ≥ -2[I⁽³⁾(1/2) + c]`", combined with the second
line of Eq. (3) for the original wire `𝒞` (twist data `W`):
`s_imp(T) ≥ -2[I⁽³⁾(x) + c - (2c/9) log(2x)]` for every `0 < x < 1`.
Only the doubling of `c` and of `I⁽³⁾(1/2)` is used. -/
theorem folded_wire_bound_cross_ratio {𝒞 𝒞f : BulkCFT} (F F₀ : BoundaryFlow 𝒞f)
    (W : TwistData 𝒞) {e : ℝ} (hc : 𝒞f.c = 2 * 𝒞.c) (hI : 𝒞f.I3 = 2 * 𝒞.I3)
    (hclean : ∀ β : ℝ, 0 < β → F₀.zB β = 1 * Real.exp (-(β * e)))
    {T x : ℝ} (hT : 0 < T) (hx0 : 0 < x) (hx1 : x < 1) :
    -2 * (W.I3fun x + 𝒞.c - 2 * 𝒞.c / 9 * Real.log (2 * x)) ≤ F.sB T - F₀.sB T := by
  have h1 := (folded_wire_bound F F₀ hc hI hclean hT).2
  have h2 := W.main_bound_cross_ratio hx0 hx1
  linarith

end BoundaryFlow

/-! ### (a) Discussion: families of bulk theories -/

/-- "Equation (3) also constrains families of bulk theories": Eq. (3) at zero temperature, solved
for the mutual information.  For every boundary flow of a bulk theory and every `0 < x < 1`,
`I⁽³⁾(x) ≥ -s_B(0) - c + (2c/9) log(2x)`. -/
theorem I3fun_ge_of_s0 {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞) (W : TwistData 𝒞) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    -F.s0 - 𝒞.c + 2 * 𝒞.c / 9 * Real.log (2 * x) ≤ W.I3fun x := by
  have h1 := F.s0_ge
  have h2 := W.main_bound_cross_ratio hx0 hx1
  linarith

/-- "If their central charges stay bounded, `s_B(0) → -∞` requires `I⁽³⁾(x) → ∞` at every fixed
cross ratio", in quantitative form for a single theory: if `c ≤ C`, then
`I⁽³⁾(x) ≥ -s_B(0) - C - (2C/9) |log(2x)|` for every `0 < x < 1`. -/
theorem I3fun_ge_of_s0_of_c_le {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞) (W : TwistData 𝒞) {C x : ℝ}
    (hC : 𝒞.c ≤ C) (hx0 : 0 < x) (hx1 : x < 1) :
    -F.s0 - C - 2 * C / 9 * |Real.log (2 * x)| ≤ W.I3fun x := by
  have h1 := I3fun_ge_of_s0 F W hx0 hx1
  have hc0 := 𝒞.c_nonneg
  have h3 : -(2 * C / 9 * |Real.log (2 * x)|) ≤ 2 * 𝒞.c / 9 * Real.log (2 * x) := by
    have ha := neg_abs_le (Real.log (2 * x))
    have hb := abs_nonneg (Real.log (2 * x))
    nlinarith
  linarith

/-- **Discussion, families of bulk theories.**

"Equation (3) also constrains families of bulk theories.  If their central charges stay bounded,
`s_B(0) → -∞` requires `I⁽³⁾(x) → ∞` at every fixed cross ratio."

`𝒞 i` is a family of bulk theories indexed by an arbitrary type, each with a boundary flow `F i`
and twist data `W i`; limits are taken along an arbitrary filter `l`.  If the central charges are
eventually bounded by `C` and the residual entropies `s_B(0)` tend to `-∞`, then `I⁽³⁾(x)` tends
to `+∞` for every fixed cross ratio `0 < x < 1`. -/
theorem tendsto_I3fun_atTop_of_tendsto_s0_atBot {ι : Type*} {l : Filter ι}
    (𝒞 : ι → BulkCFT) (F : ∀ i, BoundaryFlow (𝒞 i)) (W : ∀ i, TwistData (𝒞 i))
    {C : ℝ} (hc : ∀ᶠ i in l, (𝒞 i).c ≤ C)
    (hs : Tendsto (fun i => (F i).s0) l atBot) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun i => (W i).I3fun x) l atTop := by
  have h4 : Tendsto (fun i => -(F i).s0 - C - 2 * C / 9 * |Real.log (2 * x)|) l atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_right _ _ (tendsto_neg_atBot_atTop.comp hs))
  refine tendsto_atTop_mono' l ?_ h4
  filter_upwards [hc] with i hci
  exact I3fun_ge_of_s0_of_c_le (F i) (W i) hci hx0 hx1

/-- "If their central charges stay bounded, `s_B(0) → -∞` requires `I⁽³⁾(x) → ∞` at every fixed
cross ratio", at the symmetric cross ratio `x = 1/2` (no twist data is needed): the numbers
`I⁽³⁾(1/2)` of the family tend to `+∞`. -/
theorem tendsto_I3_atTop_of_tendsto_s0_atBot {ι : Type*} {l : Filter ι}
    (𝒞 : ι → BulkCFT) (F : ∀ i, BoundaryFlow (𝒞 i))
    {C : ℝ} (hc : ∀ᶠ i in l, (𝒞 i).c ≤ C)
    (hs : Tendsto (fun i => (F i).s0) l atBot) :
    Tendsto (fun i => (𝒞 i).I3) l atTop := by
  have h4 : Tendsto (fun i => -(F i).s0 - C) l atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_neg_atBot_atTop.comp hs)
  refine tendsto_atTop_mono' l ?_ h4
  filter_upwards [hc] with i hi
  have := (F i).s0_ge
  linarith

/-- "If their central charges stay bounded, `s_B(0) → -∞` requires `I⁽³⁾(x) → ∞` at every fixed
cross ratio", with the residual entropies replaced by boundary entropies at arbitrary positive
temperatures `T i` (because `s_B(0) ≤ s_B(T)`): if `s_B(T i) → -∞` along the family, then
`I⁽³⁾(x) → +∞`. -/
theorem tendsto_I3fun_atTop_of_tendsto_sB_atBot {ι : Type*} {l : Filter ι}
    (𝒞 : ι → BulkCFT) (F : ∀ i, BoundaryFlow (𝒞 i)) (W : ∀ i, TwistData (𝒞 i))
    {C : ℝ} (hc : ∀ᶠ i in l, (𝒞 i).c ≤ C) (T : ι → ℝ) (hT : ∀ᶠ i in l, 0 < T i)
    (hs : Tendsto (fun i => (F i).sB (T i)) l atBot) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun i => (W i).I3fun x) l atTop := by
  refine tendsto_I3fun_atTop_of_tendsto_s0_atBot 𝒞 F W hc ?_ hx0 hx1
  refine tendsto_atBot_mono' l ?_ hs
  filter_upwards [hT] with i hi
  exact (F i).s0_le_sB hi

namespace BoundaryFlow

variable {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞)

/-! ### (b) The limit `u → ∞` projects onto the vacuum -/

/-- Eq. (7), "`|a₀(u)|² = e^{πcu/6} |z_B(β)|² / Z(L, β)`", solved for the strip partition function
relative to the vacuum contribution: `a₀(u)⁻² = Z(uβ, β) / (e^{πcu/6} z_B(β)²)`. -/
theorem a0_inv_sq_eq_Zstrip_ratio {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    (F.a0 β u)⁻¹ ^ 2 = F.Zstrip (u * β) β / (Real.exp (π * 𝒞.c * u / 6) * F.zB β ^ 2) := by
  rw [inv_pow, F.eq7 hβ hu, inv_div]

/-- Eq. (19) in terms of the vacuum amplitude (through Eq. (7)): "At fixed `β`, increasing the
aspect ratio from one to `u ≥ 1` suppresses the relative contribution of a state of dimension `Δ`
by `e^{-2π(u-1)Δ}`."  Hence `0 ≤ a₀(u)⁻² - 1 ≤ [a₀(1)⁻² - 1] e^{-2π(u-1)Δ₁}` for `u ≥ 1`: this is
the rate at which "the limit `u → ∞` projects onto the vacuum". -/
theorem a0_inv_sq_sub_one_le {β u : ℝ} (hβ : 0 < β) (hu : 1 ≤ u) :
    0 ≤ (F.a0 β u)⁻¹ ^ 2 - 1 ∧
    (F.a0 β u)⁻¹ ^ 2 - 1
      ≤ ((F.a0 β 1)⁻¹ ^ 2 - 1) * Real.exp (-(2 * π * (u - 1) * 𝒞.gap)) := by
  rw [F.a0_inv_sq_eq_Zstrip_ratio hβ (lt_of_lt_of_le one_pos hu)]
  exact F.eq19 hβ hu

/-- "Equation (17) bounds the prefactor uniformly in `B` and `T`.  The bulk gap sets the
convergence rate for each bulk theory": the projection onto the vacuum is uniform in the boundary
interaction and the temperature,
`a₀(u)⁻² - 1 ≤ [e^{2(I⁽³⁾(1/2) + c - πc/12)} - 1] e^{-2π(u-1)Δ₁}` for `u ≥ 1`. -/
theorem a0_inv_sq_sub_one_le_uniform {β u : ℝ} (hβ : 0 < β) (hu : 1 ≤ u) :
    (F.a0 β u)⁻¹ ^ 2 - 1
      ≤ (Real.exp (2 * (𝒞.I3 + 𝒞.c - π * 𝒞.c / 12)) - 1)
          * Real.exp (-(2 * π * (u - 1) * 𝒞.gap)) :=
  (F.a0_inv_sq_sub_one_le hβ hu).2.trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_right (F.a0_inv_sq_le hβ) 1) (Real.exp_pos _).le)

/-- "The limit `u → ∞` projects onto the vacuum": `a₀(u)⁻² → 1`, i.e. (by Eq. (7)) the strip
partition function is asymptotically its vacuum contribution,
`Z(uβ, β) / (e^{πcu/6} z_B(β)²) → 1`. -/
theorem tendsto_a0_inv_sq_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun u => (F.a0 β u)⁻¹ ^ 2) atTop (𝓝 1) := by
  have hgap := 𝒞.gap_pos
  have h1 : Tendsto (fun u : ℝ => 2 * π * (u - 1) * 𝒞.gap) atTop atTop :=
    ((tendsto_atTop_add_const_right atTop (-1) tendsto_id).const_mul_atTop
      (by positivity : (0 : ℝ) < 2 * π)).atTop_mul_const hgap
  have h2 : Tendsto (fun u : ℝ => ((F.a0 β 1)⁻¹ ^ 2 - 1)
      * Real.exp (-(2 * π * (u - 1) * 𝒞.gap))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul ((F.a0 β 1)⁻¹ ^ 2 - 1)
    rwa [mul_zero] at h
  have h3 : Tendsto (fun u => (F.a0 β u)⁻¹ ^ 2 - 1) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      exact (F.a0_inv_sq_sub_one_le hβ hu).1
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      exact (F.a0_inv_sq_sub_one_le hβ hu).2
  simpa using h3.add_const 1

/-- **"The limit `u → ∞` projects onto the vacuum."**

"At fixed `β`, propagation over a long strip projects onto the bulk vacuum."  For every `β > 0`
the vacuum amplitude `a₀(u) = ⟨0|ψ_u⟩` of the normalised strip state tends to `1` as the aspect
ratio `u = L/β` tends to infinity.  (From Eq. (7) and Eq. (19): `a0_inv_sq_sub_one_le`.) -/
theorem tendsto_a0_atTop {β : ℝ} (hβ : 0 < β) : Tendsto (F.a0 β) atTop (𝓝 1) := by
  have h := F.tendsto_a0_inv_sq_atTop hβ
  have h2 : Tendsto (fun u => (Real.sqrt ((F.a0 β u)⁻¹ ^ 2))⁻¹) atTop (𝓝 1) := by
    have := ((Real.continuous_sqrt.tendsto 1).comp h).inv₀ (by simp)
    simpa using this
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [Real.sqrt_sq (inv_pos.2 (F.a0_pos hβ hu)).le, inv_inv]

/-- "The limit `u → ∞` projects onto the vacuum **but makes the Casimir term in Eq. (10)
diverge**."  For `c > 0` the right-hand side `log a₀(u) - πcu/12` of Eq. (10) tends to `-∞` as
`u → ∞`, so the bound (10) becomes empty on long strips ("We will bound the vacuum fraction on
the square strip `L = β`").

The hypothesis `0 < c` cannot be dropped: for `c = 0` the Casimir term vanishes and `a₀ = 1`
(`a0_eq_one_of_c_eq_zero`), so the right-hand side of Eq. (10) is identically zero. -/
theorem tendsto_eq10_rhs_atBot (hc : 0 < 𝒞.c) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun u => Real.log (F.a0 β u) - π * 𝒞.c * u / 12) atTop atBot := by
  have h1 : Tendsto (fun u : ℝ => -(π * 𝒞.c / 12 * u)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity))
  refine tendsto_atBot_mono' atTop ?_ h1
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have h := MainBound.log_a0_nonpos F hβ hu
  linarith

/-- "Denote its normalized state by `|ψ_u⟩`.  Its vacuum amplitude `a₀(u) = ⟨0|ψ_u⟩` determines
the vacuum fraction": the norm of the unnormalised strip state in terms of the vacuum amplitude,
`‖e^{-πuD}|B_β⟩‖² = z_B(β)² a₀(u)⁻²`. -/
theorem norm_sq_ψt_eq_a0 {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ‖F.ψt β u‖ ^ 2 = F.zB β ^ 2 * (F.a0 β u)⁻¹ ^ 2 := by
  have hz := (F.zB_pos hβ).ne'
  have hn := (F.norm_ψt_pos hβ hu).ne'
  rw [a0]
  field_simp

/-- "At fixed `β`, propagation over a long strip projects onto the bulk vacuum.  Its amplitude
`z_B(β) = ⟨0|B_β⟩` is the boundary partition function": `‖e^{-πuD}|B_β⟩‖² → z_B(β)²` as
`u → ∞`. -/
theorem tendsto_norm_sq_ψt_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun u => ‖F.ψt β u‖ ^ 2) atTop (𝓝 (F.zB β ^ 2)) := by
  have h := (F.tendsto_a0_inv_sq_atTop hβ).const_mul (F.zB β ^ 2)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact (F.norm_sq_ψt_eq_a0 hβ hu).symm

/-- "At fixed `β`, propagation over a long strip projects onto the bulk vacuum.  Its amplitude
`z_B(β) = ⟨0|B_β⟩` is the boundary partition function": `‖e^{-πuD}|B_β⟩‖ → z_B(β)` as
`u → ∞`. -/
theorem tendsto_norm_ψt_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun u => ‖F.ψt β u‖) atTop (𝓝 (F.zB β)) := by
  have h := (Real.continuous_sqrt.tendsto _).comp (F.tendsto_norm_sq_ψt_atTop hβ)
  rw [Real.sqrt_sq (F.zB_pos hβ).le] at h
  refine h.congr fun u => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_sq (norm_nonneg _)]

/-- "At fixed `β`, propagation over a long strip projects onto the bulk vacuum.  Its amplitude
`z_B(β) = ⟨0|B_β⟩` is the boundary partition function", in the open channel: by Eq. (6) the strip
partition function with the bulk factor removed converges to the square of the boundary partition
function, `e^{-πcL/(6β)} Z(L, β) → z_B(β)²` as `L → ∞`. -/
theorem tendsto_Zstrip_div_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun L => F.Zstrip L β / Real.exp (π * 𝒞.c * L / (6 * β))) atTop
      (𝓝 (F.zB β ^ 2)) := by
  have h1 : Tendsto (fun L : ℝ => L / β) atTop atTop := tendsto_id.atTop_div_const hβ
  have h := (F.tendsto_norm_sq_ψt_atTop hβ).comp h1
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [Function.comp_apply]
  rw [F.eq6 hL hβ, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- "Propagation over a long strip projects onto the bulk vacuum.  Its amplitude
`z_B(β) = ⟨0|B_β⟩` is the boundary partition function": the squared distance of the strip state
from its vacuum component is the nonvacuum weight,
`‖e^{-πuD}|B_β⟩ - z_B(β)|0⟩‖² = ‖e^{-πuD}|B_β⟩‖² - z_B(β)²`. -/
theorem norm_sq_ψt_sub_vac {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ‖F.ψt β u - ((F.zB β : ℝ) : ℂ) • 𝒞.Ω‖ ^ 2 = ‖F.ψt β u‖ ^ 2 - F.zB β ^ 2 := by
  have hz := (F.zB_pos hβ).le
  have h1 : ⟪F.ψt β u, ((F.zB β : ℝ) : ℂ) • 𝒞.Ω⟫_ℂ = ((F.zB β ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm, F.inner_vac_ψt hβ hu, Complex.conj_ofReal]
    push_cast
    ring
  rw [@norm_sub_sq ℂ, h1, norm_smul, 𝒞.norm_Ω, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hz]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

/-- **"At fixed `β`, propagation over a long strip projects onto the bulk vacuum.  Its amplitude
`z_B(β) = ⟨0|B_β⟩` is the boundary partition function."**

In the Hilbert-space norm, `e^{-πuD}|B_β⟩ → z_B(β)|0⟩` as `u → ∞`, for every `β > 0`. -/
theorem tendsto_ψt_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (F.ψt β) atTop (𝓝 (((F.zB β : ℝ) : ℂ) • 𝒞.Ω)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun u => ‖F.ψt β u‖ ^ 2 - F.zB β ^ 2) atTop (𝓝 0) := by
    have h := (F.tendsto_norm_sq_ψt_atTop hβ).sub_const (F.zB β ^ 2)
    rwa [sub_self] at h
  have h := (Real.continuous_sqrt.tendsto _).comp h0
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  simp only [Function.comp_apply]
  rw [← F.norm_sq_ψt_sub_vac hβ hu, Real.sqrt_sq (norm_nonneg _)]

/-- "Denote its normalized state by `|ψ_u⟩`.  Its vacuum amplitude `a₀(u) = ⟨0|ψ_u⟩` determines
the vacuum fraction": the definition `F.a0 β u = z_B(β)/‖e^{-πuD}|B_β⟩‖` is the inner product of
the vacuum with the normalised state `|ψ_u⟩ = e^{-πuD}|B_β⟩ / ‖e^{-πuD}|B_β⟩‖`. -/
theorem inner_vac_normalized_ψt {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ⟪𝒞.Ω, ((‖F.ψt β u‖⁻¹ : ℝ) : ℂ) • F.ψt β u⟫_ℂ = ((F.a0 β u : ℝ) : ℂ) := by
  rw [inner_smul_right, F.inner_vac_ψt hβ hu, ← Complex.ofReal_mul, a0, div_eq_inv_mul]

/-- "Denote its normalized state by `|ψ_u⟩`": the vector
`|ψ_u⟩ = e^{-πuD}|B_β⟩ / ‖e^{-πuD}|B_β⟩‖` is a unit vector (the strip state does not vanish). -/
theorem norm_normalized_ψt {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ‖((‖F.ψt β u‖⁻¹ : ℝ) : ℂ) • F.ψt β u‖ = 1 := by
  have hn := F.norm_ψt_pos hβ hu
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn),
    inv_mul_cancel₀ hn.ne']

/-- **"The limit `u → ∞` projects onto the vacuum"**, for the normalised strip state: in the
Hilbert-space norm, `|ψ_u⟩ = e^{-πuD}|B_β⟩ / ‖e^{-πuD}|B_β⟩‖ → |0⟩` as `u → ∞`, for every
`β > 0`. -/
theorem tendsto_normalized_ψt_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun u => ((‖F.ψt β u‖⁻¹ : ℝ) : ℂ) • F.ψt β u) atTop (𝓝 𝒞.Ω) := by
  have hz := (F.zB_pos hβ).ne'
  have h1 : Tendsto (fun u => ((‖F.ψt β u‖⁻¹ : ℝ) : ℂ)) atTop (𝓝 (((F.zB β)⁻¹ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((F.tendsto_norm_ψt_atTop hβ).inv₀ hz)
  have h := h1.smul (F.tendsto_ψt_atTop hβ)
  rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hz, Complex.ofReal_one, one_smul] at h

end BoundaryFlow

/-! ### (c) The dimension of the three-cycle twist field -/

/-- The scaling dimension `Δ_n = (c/12)(n - 1/n)` of the `n`-cycle twist field of the `n`-fold
replica theory of a CFT with central charge `c` (conformal weights
`h = h̄ = (c/24)(n - 1/n)`), for `n ≥ 1`.

"The coefficient `2c/9` is the scaling dimension of the three-cycle twist field"
(`twistFieldDim_three`). -/
noncomputable def twistFieldDim (c : ℝ) (n : ℕ) : ℝ := c / 12 * (n - 1 / n)

/-- **"The coefficient `2c/9` is the scaling dimension of the three-cycle twist field."**
`(c/12)(3 - 1/3) = 2c/9`. -/
theorem twistFieldDim_three (c : ℝ) : twistFieldDim c 3 = 2 * c / 9 := by
  unfold twistFieldDim
  norm_num
  ring

/-- Companion of "The coefficient `2c/9` is the scaling dimension of the three-cycle twist
field" at Rényi index two: the two-cycle twist field has dimension `(c/12)(2 - 1/2) = c/8`. -/
theorem twistFieldDim_two (c : ℝ) : twistFieldDim c 2 = c / 8 := by
  unfold twistFieldDim
  norm_num
  ring

/-- Sanity check of the formula behind "The coefficient `2c/9` is the scaling dimension of the
three-cycle twist field": the one-cycle (the identity) has dimension `0`. -/
theorem twistFieldDim_one (c : ℝ) : twistFieldDim c 1 = 0 := by
  unfold twistFieldDim
  norm_num

namespace TwistData

variable {𝒞 : BulkCFT} (W : TwistData 𝒞)

/-- "Crossing of the twist-field four-point function [10] gives
`I⁽³⁾(x) - I⁽³⁾(1-x) = (2c/9) log (x/(1-x))`.  The coefficient `2c/9` is the scaling dimension of
the three-cycle twist field": the crossing relation `TwistData.crossing` with its coefficient
written as `twistFieldDim c 3`. -/
theorem crossing_twistFieldDim {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    W.I3fun x - W.I3fun (1 - x) = twistFieldDim 𝒞.c 3 * Real.log (x / (1 - x)) := by
  rw [twistFieldDim_three]
  exact W.crossing x hx0 hx1

/-- "The coefficient `2c/9` is the scaling dimension of the three-cycle twist field.
Differentiating at `x = 1/2` gives `∂_{log x} I⁽³⁾ = 2c/9` there. […] so `I⁽³⁾(x)` lies above its
tangent at `x = 1/2`": the slope of the tangent in `TwistData.tangent_bound` is the dimension of
the three-cycle twist field. -/
theorem tangent_bound_twistFieldDim {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    𝒞.I3 + twistFieldDim 𝒞.c 3 * Real.log (2 * x) ≤ W.I3fun x := by
  rw [twistFieldDim_three]
  exact W.tangent_bound hx0 hx1

end TwistData

namespace BoundaryFlow

variable {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞)

/-! ### (d) Product theories -/

/-- **Product theories.**

"Since `I⁽³⁾(1/2)` is additive for the product vacuum, the second boson shifts the lower bound by
a constant throughout the flow."

Additivity is a hypothesis: `𝒞` is a bulk theory (the product) whose central charge and mutual
information are sums, `c = c₁ + c₂` and `I⁽³⁾(1/2) = I₁ + I₂`.  Then the lower bound of Eq. (3)
for `𝒞` is the bound `-I₁ - c₁` of the first factor shifted by the constant `I₂ + c₂` of the
second factor, and it holds for every boundary flow of `𝒞` at every temperature ("throughout the
flow"): `s_B(T) ≥ (-I₁ - c₁) - (I₂ + c₂)`. -/
theorem product_theory_bound {c₁ c₂ I₁ I₂ : ℝ} (hc : 𝒞.c = c₁ + c₂) (hI : 𝒞.I3 = I₁ + I₂)
    {T : ℝ} (hT : 0 < T) :
    -𝒞.I3 - 𝒞.c = (-I₁ - c₁) - (I₂ + c₂) ∧ (-I₁ - c₁) - (I₂ + c₂) ≤ F.sB T := by
  have h := F.main_bound hT
  rw [hc, hI] at h ⊢
  exact ⟨by ring, by linarith⟩

/-- "Since `I⁽³⁾(1/2)` is additive for the product vacuum, the second boson shifts the lower bound
by a constant throughout the flow", at zero temperature: the residual entropy of every boundary
flow of the product theory obeys `s_B(0) ≥ (-I₁ - c₁) - (I₂ + c₂)`. -/
theorem product_theory_bound_s0 {c₁ c₂ I₁ I₂ : ℝ} (hc : 𝒞.c = c₁ + c₂) (hI : 𝒞.I3 = I₁ + I₂) :
    (-I₁ - c₁) - (I₂ + c₂) ≤ F.s0 := by
  have h := F.s0_ge
  rw [hc, hI] at h
  linarith

/-- "Add a second compact boson of fixed radius and boundary condition.  The product theory has
`c = 2` […].  Since `I⁽³⁾(1/2)` is additive for the product vacuum, the second boson shifts the
lower bound by a constant throughout the flow": for `c = 1 + 1` and `I⁽³⁾(1/2) = I₁ + I₂` the
bound reads `s_B(T) ≥ (-I₁ - 1) - (I₂ + 1)`, where `I₂ + 1` does not depend on the radius of the
first boson, on the boundary flow or on the temperature. -/
theorem product_theory_bound_two_bosons {I₁ I₂ : ℝ} (hc : 𝒞.c = 2) (hI : 𝒞.I3 = I₁ + I₂)
    {T : ℝ} (hT : 0 < T) : (-I₁ - 1) - (I₂ + 1) ≤ F.sB T :=
  (F.product_theory_bound (c₁ := 1) (c₂ := 1) (by rw [hc]; norm_num) hI hT).2

/-! ### (e) The residual entropy at any fixed aspect ratio, without the estimate (S4) -/

/-- **The residual entropy exists and is finite, from any fixed aspect ratio.**

"At any fixed `u`, the pressure estimate (12) therefore bounds the exponent uniformly in `B` and
`T`.  Together with Eqs. (10) and (14), this already excludes an infinite entropy loss."

For every aspect ratio `u > 0` there are real numbers `s0 = s_B(0)` and `eB = e_B` such that
* `s_B(T) → s0` as `T ↓ 0` ("the residual entropy `s_B(0) = lim_{T→0} s_B(T)` exists and is
  finite"), with `s0 ≥ -I⁽³⁾(1/2) - c K(u)` and `s0 ≤ s_B(T)` for all `T > 0`;
* `s_B` decreases upon cooling;
* `F_B(T) → eB` as `T ↓ 0`, `F_B(T) = e_B - ∫₀ᵀ s_B`, and `F_B(T) = e_B - T s_B(0) + o(T)`
  (Eq. (18)).

Here `K(u) = aspectK u` is the explicit coefficient of `Core/Complements.lean`.  The proof is
`residual_entropy` (`Thermo/Abstract.lean`) with `m = -I⁽³⁾(1/2) - c K(u)`, the thermal g-theorem
and `sB_ge_of_aspect_ratio`.  It does **not** use the numerical estimate (S4): by a walk through
the transitive closure of the constants used by the proof term (see the module docstring), this
theorem depends neither on `BoundaryFlow.main_bound`, `BoundaryFlow.eq17`,
`BoundaryFlow.lowT_residual`, `BoundaryFlow.tendsto_sB` nor on `Geometry.coefficient_lt_one`; of
the constants `ℓ`, `λ` of Eq. (S3) only the positivity is used. -/
theorem exists_residual_entropy_of_aspect_ratio {u : ℝ} (hu : 0 < u) :
    ∃ s0 eB : ℝ, -𝒞.I3 - 𝒞.c * aspectK u ≤ s0 ∧ Tendsto F.sB (𝓝[>] 0) (𝓝 s0) ∧
      (∀ T, 0 < T → s0 ≤ F.sB T) ∧ MonotoneOn F.sB (Set.Ioi 0) ∧
      Tendsto F.FB (𝓝[>] 0) (𝓝 eB) ∧
      (∀ T, 0 < T → F.FB T = eB - ∫ t in (0 : ℝ)..T, F.sB t) ∧
      (fun T => F.FB T - (eB - T * s0)) =o[𝓝[>] 0] (fun T => T) :=
  residual_entropy F.FB F.g_theorem (fun _ hT => F.differentiableAt_FB hT)
    (-𝒞.I3 - 𝒞.c * aspectK u) (fun _ hT => F.sB_ge_of_aspect_ratio hT hu)

/-- "Since `s_B(T)` decreases upon cooling and is bounded below […], the residual entropy
`s_B(0) = lim_{T→0} s_B(T)` exists and is finite", with the lower bound taken from any fixed
aspect ratio `u > 0` ("At any fixed `u` […] this already excludes an infinite entropy loss"):
`F.s0` (defined as a `limUnder`) is an honest limit of `s_B(T)` as `T ↓ 0`, and
`s_B(0) ≥ -I⁽³⁾(1/2) - c K(u)`.

Same conclusions as `tendsto_sB` and `s0_ge_of_aspect_ratio`, but (like
`exists_residual_entropy_of_aspect_ratio`) proved without `main_bound` and without the numerical
estimate (S4). -/
theorem tendsto_sB_of_aspect_ratio {u : ℝ} (hu : 0 < u) :
    Tendsto F.sB (𝓝[>] 0) (𝓝 F.s0) ∧ -𝒞.I3 - 𝒞.c * aspectK u ≤ F.s0 := by
  obtain ⟨s, e, h1, h2, -⟩ := F.exists_residual_entropy_of_aspect_ratio hu
  have hs : F.s0 = s := h2.limUnder_eq
  rw [hs]
  exact ⟨h2, h1⟩

/-- "Together with Eqs. (10) and (14), this already excludes an infinite entropy loss": for every
aspect ratio `u > 0` the entropy lost upon cooling from `T₀` to zero temperature is finite,
`0 ≤ s_B(T₀) - s_B(0) ≤ s_B(T₀) + I⁽³⁾(1/2) + c K(u)`.

Same statement as `entropy_loss_le_of_aspect_ratio`, but (like
`exists_residual_entropy_of_aspect_ratio`) proved without `main_bound` and without the numerical
estimate (S4). -/
theorem entropy_loss_finite_of_aspect_ratio {T0 u : ℝ} (hT0 : 0 < T0) (hu : 0 < u) :
    0 ≤ F.sB T0 - F.s0 ∧ F.sB T0 - F.s0 ≤ F.sB T0 + 𝒞.I3 + 𝒞.c * aspectK u := by
  obtain ⟨s, e, h1, h2, h3, -⟩ := F.exists_residual_entropy_of_aspect_ratio hu
  have hs : F.s0 = s := h2.limUnder_eq
  rw [hs]
  have := h3 T0 hT0
  exact ⟨by linarith, by linarith⟩

end BoundaryFlow

/-- **The residual entropy exists and is finite, from any fixed aspect ratio**: the theorem
`BoundaryFlow.exists_residual_entropy_of_aspect_ratio` under its unqualified name, with the
boundary flow as an explicit argument.

"At any fixed `u`, the pressure estimate (12) therefore bounds the exponent uniformly in `B` and
`T`.  Together with Eqs. (10) and (14), this already excludes an infinite entropy loss."

For every boundary flow `F` and every aspect ratio `u > 0`, the limit
`s_B(0) = lim_{T ↓ 0} s_B(T)` exists, is finite and is at least `-I⁽³⁾(1/2) - c K(u)`, and Eq. (18)
holds.  The proof uses `residual_entropy` and `BoundaryFlow.sB_ge_of_aspect_ratio` only; it does
not depend on `BoundaryFlow.main_bound` or on `Geometry.coefficient_lt_one` (the numerical
estimate (S4)), as checked by a walk through the constants used by the proof term (see the module
docstring). -/
theorem exists_residual_entropy_of_aspect_ratio {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞) {u : ℝ}
    (hu : 0 < u) :
    ∃ s0 eB : ℝ, -𝒞.I3 - 𝒞.c * BoundaryFlow.aspectK u ≤ s0 ∧ Tendsto F.sB (𝓝[>] 0) (𝓝 s0) ∧
      (∀ T, 0 < T → s0 ≤ F.sB T) ∧ MonotoneOn F.sB (Set.Ioi 0) ∧
      Tendsto F.FB (𝓝[>] 0) (𝓝 eB) ∧
      (∀ T, 0 < T → F.FB T = eB - ∫ t in (0 : ℝ)..T, F.sB t) ∧
      (fun T => F.FB T - (eB - T * s0)) =o[𝓝[>] 0] (fun T => T) :=
  BoundaryFlow.exists_residual_entropy_of_aspect_ratio F hu

end ImpurityBound

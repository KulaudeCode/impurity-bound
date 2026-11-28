import Mathlib

/-!
# Abstract thermodynamics of the boundary free energy: Eqs. (9), (4), (18) and Sec. S2

This file contains the real-analysis steps of the paper *Bulk Entanglement Bounds Quantum Impurity
Entropy from Below* that only use convexity, monotonicity and differentiability of the
thermodynamic potentials.  No quantum field theory enters here: the physical inputs (the thermal
g-theorem, the closed-channel vacuum bound, the entropy bound (3), the approximation (19)) are
hypotheses of the theorems, exactly as listed in the blueprint.

## Sentences and equations of the paper formalized here

* **Eq. (9)** (`tangent_bracket`, `tangent_bracket_all`).
  > "The thermal g-theorem makes `F_B` concave, so a tangent at any `T > 0` bounds it above as
  > `T ↓ 0`.  The closed-channel vacuum bounds `F_B(T)` below by half the strip free energy
  > `F_BB(L,T)`.  At fixed `L` the latter increases upon cooling [...].  Thus `F_B` has a finite
  > limit `e_B` at zero temperature.  The strip free energy and the tangent bound bracket it at
  > any `T > 0`:  `½ F_BB(L,T) ≤ e_B ≤ F_B(T) + T s_B(T)`."

  Here `s_B(T) = -F_B'(T)` (Eq. (8)).  The first inequality of **Eq. (10)**,
  `s_B(T) ≥ [F_BB(L,T)/2 - F_B(T)]/T`, is the immediate corollary `entropy_ge_of_tangent_bracket`.

* **Residual entropy and Eq. (18)** (`residual_entropy`).
  > "Since `s_B(T)` decreases upon cooling and is bounded below by Eq. (3), the residual entropy
  > `s_B(0) = lim_{T→0} s_B(T)` exists and is finite."
  > "Since `s_B(T) → s_B(0)`, integrating `-F_B' = s_B` from zero gives
  > `F_B(T) = e_B - ∫₀ᵀ s_B(t) dt = e_B - T s_B(0) + o(T)`."

  The lower bound of Eq. (3) enters as the hypothesis `m ≤ -F_B'(T)` (in the application
  `m = -I⁽³⁾(1/2) - c`); "decreases upon cooling" is *derived* from concavity of `F_B`.

* **Eq. (4)** (`entropy_loss_integral`, `entropy_loss_bounds`).
  > "In terms of the boundary heat capacity `C_B(T) = T ∂_T s_B(T)`, the entropy lost upon cooling
  > from `T₀` obeys `0 ≤ s_B(T₀) - s_B(0) = ∫₀^{T₀} C_B(T)/T dT ≤ s_B(T₀) + I⁽³⁾(1/2) + c`."

  The integrand is written literally as `(T * deriv sB T) / T = C_B(T)/T`.  Integrability of the
  integrand on `(0, T₀]` is part of the conclusion (it is not assumed; `s_B'` is not assumed
  continuous).

* **Sec. S2, first paragraph** (`strip_entropy_limit`): Eq. (1) follows from Eq. (8).
  > "Thus `log Z(L,β) = πcL/(6β) + 2 log z_B(β) + O(e^{-γL})` uniformly near `β₀`, with `γ > 0`.
  > By convexity, the forward and backward difference quotients of `log Z` bracket its `β`
  > derivative.  With step `ε = β₀(β₀/L)²`, the errors from the extensive term and the remainder
  > are `O(Lε)` and `O(e^{-γL}/ε)`, respectively.  Both vanish as `L → ∞`.  Since `z_B` is
  > differentiable at finite temperature, applying `1 - β∂_β` recovers the strip entropy
  > subtraction (1)."

  With `G L β = log Z(L,β)` and `J β = 2 log z_B(β)` the conclusion reads
  `(1 - β∂_β) log Z(L,β) - (πc/3) L/β → (1 - β∂_β) 2 log z_B(β)` as `L → ∞`, at `β = β₀`.
  The proof uses exactly the step `ε = β₀(β₀/L)²` of the paper; the pointwise bracketing is
  `Thermo.deriv_bracket_of_approx`.

## Interface

`tangent_bracket`, `residual_entropy`, `entropy_loss_integral`, `strip_entropy_limit` are stated
verbatim as in the blueprint (section M14).  The remaining statements are auxiliary; general
purpose helper lemmas live in the namespace `ImpurityBound.Thermo`.

The section "Sanity checks" at the end instantiates every interface theorem on an explicit model
(a conformal boundary, `F_B(T) = e_B - T log g`), which shows that the hypotheses are jointly
satisfiable.
-/

open Filter Topology Set MeasureTheory

namespace ImpurityBound

/-! ### Concave functions near zero temperature: Eq. (9) -/

namespace Thermo

/-- A concave function on `(0, ∞)` that is bounded below on some interval `(0, T)` has a finite
limit at `0⁺`.  (The secant slopes `(f T - f t)/(T - t)` increase as `t ↓ 0` by concavity and are
bounded above because `f` is bounded below.) -/
theorem concaveOn_exists_tendsto_nhdsGT_zero {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ioi 0) f)
    {T : ℝ} (hT : 0 < T) {m : ℝ} (hm : ∀ t ∈ Set.Ioo 0 T, m ≤ f t) :
    ∃ e, Tendsto f (𝓝[>] 0) (𝓝 e) := by
  have hT2 : 0 < T / 2 := by positivity
  have hanti : AntitoneOn (slope f T) (Set.Ioo 0 (T / 2)) := by
    refine (hconc.antitoneOn_slope_lt (mem_Ioi.2 hT)).mono ?_
    intro t ht
    exact ⟨mem_Ioi.2 ht.1, by linarith [ht.2]⟩
  have hbdd : BddAbove (slope f T '' Set.Ioo 0 (T / 2)) := by
    refine ⟨|f T - m| * (2 / T), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have htT : t < T := by linarith [ht.2]
    have h1 : 0 < T - t := by linarith
    have h2 : T / 2 ≤ T - t := by linarith [ht.2]
    rw [slope_comm, slope_def_field]
    have h3 : f T - f t ≤ |f T - m| := by
      have := hm t ⟨ht.1, htT⟩
      exact le_trans (by linarith) (le_abs_self _)
    calc (f T - f t) / (T - t) ≤ |f T - m| / (T - t) := by gcongr
      _ ≤ |f T - m| / (T / 2) := by gcongr
      _ = |f T - m| * (2 / T) := by field_simp
  have hne : (Set.Ioo (0 : ℝ) (T / 2)).Nonempty := nonempty_Ioo.2 hT2
  have hlim := hanti.tendsto_nhdsWithin_Ioo_right hne hbdd
  set s := sSup (slope f T '' Set.Ioo 0 (T / 2)) with hs
  refine ⟨f T + (0 - T) * s, ?_⟩
  have hf : f = fun t => f T + (t - T) * slope f T t := by
    funext t
    have := sub_smul_slope f T t
    simp only [smul_eq_mul, vsub_eq_sub] at this
    linarith
  rw [hf]
  have hid : Tendsto (fun t : ℝ => t - T) (𝓝[>] 0) (𝓝 (0 - T)) :=
    ((continuous_id.sub continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using tendsto_const_nhds.add (hid.mul hlim)

end Thermo

/-- **Eq. (9).**  `FB` is the boundary free energy `F_B(T)` and `FBB` the strip free energy
`F_BB(L, ·)` at a fixed width `L`.  If `F_B` is concave (thermal g-theorem), `F_BB` increases upon
cooling, and `½ F_BB ≤ F_B` (closed-channel vacuum), then `F_B` has a finite zero-temperature
limit `e_B`, and at every temperature `T > 0` at which `F_B` is differentiable
`½ F_BB(L,T) ≤ e_B ≤ F_B(T) + T s_B(T)`, with `s_B(T) = -F_B'(T)`. -/
theorem tangent_bracket (FB FBB : ℝ → ℝ) (hconc : ConcaveOn ℝ (Set.Ioi 0) FB)
    (hanti : AntitoneOn FBB (Set.Ioi 0)) (hle : ∀ T, 0 < T → FBB T / 2 ≤ FB T)
    {T : ℝ} (hT : 0 < T) (hdiff : DifferentiableAt ℝ FB T) :
    ∃ eB, Tendsto FB (𝓝[>] 0) (𝓝 eB) ∧ FBB T / 2 ≤ eB ∧ eB ≤ FB T + T * (-deriv FB T) := by
  -- below `T` the free energy is bounded below by the strip free energy at `T`
  have hlow : ∀ t ∈ Set.Ioo 0 T, FBB T / 2 ≤ FB t := by
    intro t ht
    have h1 : FBB T ≤ FBB t := hanti (mem_Ioi.2 ht.1) (mem_Ioi.2 hT) ht.2.le
    have h2 := hle t ht.1
    linarith
  obtain ⟨eB, heB⟩ := Thermo.concaveOn_exists_tendsto_nhdsGT_zero hconc hT hlow
  have hmem : Set.Ioo 0 T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hT
  refine ⟨eB, heB, ?_, ?_⟩
  · exact ge_of_tendsto heB (eventually_of_mem hmem hlow)
  · -- the tangent at `T` lies above the concave function `FB`
    have hup : ∀ t ∈ Set.Ioo 0 T, FB t ≤ FB T - deriv FB T * (T - t) := by
      intro t ht
      have h1 := hconc.deriv_le_slope (mem_Ioi.2 ht.1) (mem_Ioi.2 hT) ht.2 hdiff
      rw [slope_def_field, le_div_iff₀ (by linarith [ht.2])] at h1
      linarith
    have hlim : Tendsto (fun t : ℝ => FB T - deriv FB T * (T - t)) (𝓝[>] 0)
        (𝓝 (FB T - deriv FB T * (T - 0))) :=
      ((continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).tendsto
        0).mono_left nhdsWithin_le_nhds
    have := le_of_tendsto_of_tendsto heB hlim (eventually_of_mem hmem hup)
    linarith

/-- **Eq. (9)** with one zero-temperature energy `e_B` for all widths `L` and all temperatures
`T` (the limit of `F_B` at `0⁺` is unique).  `FBB L T` is the strip free energy. -/
theorem tangent_bracket_all (FB : ℝ → ℝ) (FBB : ℝ → ℝ → ℝ)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) FB)
    (hanti : ∀ L, 0 < L → AntitoneOn (FBB L) (Set.Ioi 0))
    (hle : ∀ L T, 0 < L → 0 < T → FBB L T / 2 ≤ FB T)
    (hdiff : ∀ T, 0 < T → DifferentiableAt ℝ FB T) :
    ∃ eB, Tendsto FB (𝓝[>] 0) (𝓝 eB) ∧
      ∀ L T, 0 < L → 0 < T → FBB L T / 2 ≤ eB ∧ eB ≤ FB T + T * (-deriv FB T) := by
  obtain ⟨eB, heB, -, -⟩ := tangent_bracket FB (FBB 1) hconc (hanti 1 one_pos)
    (fun T hT => hle 1 T one_pos hT) one_pos (hdiff 1 one_pos)
  refine ⟨eB, heB, fun L T hL hT => ?_⟩
  obtain ⟨eB', heB', h1, h2⟩ := tangent_bracket FB (FBB L) hconc (hanti L hL)
    (fun T hT => hle L T hL hT) hT (hdiff T hT)
  rw [tendsto_nhds_unique heB heB']
  exact ⟨h1, h2⟩

/-- **Eq. (10), first inequality**: under the hypotheses of Eq. (9),
`s_B(T) ≥ [F_BB(L,T)/2 - F_B(T)]/T`. -/
theorem entropy_ge_of_tangent_bracket (FB FBB : ℝ → ℝ) (hconc : ConcaveOn ℝ (Set.Ioi 0) FB)
    (hanti : AntitoneOn FBB (Set.Ioi 0)) (hle : ∀ T, 0 < T → FBB T / 2 ≤ FB T)
    {T : ℝ} (hT : 0 < T) (hdiff : DifferentiableAt ℝ FB T) :
    (FBB T / 2 - FB T) / T ≤ -deriv FB T := by
  obtain ⟨eB, -, h1, h2⟩ := tangent_bracket FB FBB hconc hanti hle hT hdiff
  rw [div_le_iff₀ hT]
  linarith

/-! ### Residual entropy and Eq. (18) -/

namespace Thermo

/-- A function that is monotone on `(0, ∞)` and bounded below there is interval integrable on
`0..T` for every `T > 0` (its value at `0` is irrelevant). -/
theorem intervalIntegrable_of_monotoneOn_Ioi {s : ℝ → ℝ} (hmono : MonotoneOn s (Set.Ioi 0))
    {m : ℝ} (hm : ∀ t, 0 < t → m ≤ s t) {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable s volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  have hmeas : AEStronglyMeasurable s (volume.restrict (Set.Ioc 0 T)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
      (hmono.mono Ioc_subset_Ioi_self)).aestronglyMeasurable
  refine Integrable.of_bound hmeas (max |m| |s T|) ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
  have h1 : m ≤ s t := hm t ht.1
  have h2 : s t ≤ s T := hmono (mem_Ioi.2 ht.1) (mem_Ioi.2 hT) ht.2
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have := neg_abs_le m
    have := le_max_left |m| |s T|
    linarith
  · have := le_abs_self (s T)
    have := le_max_right |m| |s T|
    linarith

end Thermo

/-- **Residual entropy and Eq. (18).**  Let `FB` be concave on `(0, ∞)` (thermal g-theorem) and
differentiable, and let the boundary entropy `s_B = -F_B'` be bounded below by `m` (Eq. (3), with
`m = -I⁽³⁾(1/2) - c`).  Then

* `s_B` is monotone ("decreases upon cooling") and has a finite limit `s0 = s_B(0) ≥ m` as
  `T ↓ 0`, with `s_B(0) ≤ s_B(T)` for all `T > 0`;
* `F_B` has a finite limit `eB = e_B` as `T ↓ 0`;
* `F_B(T) = e_B - ∫₀ᵀ s_B(t) dt` for every `T > 0`;
* `F_B(T) = e_B - T s_B(0) + o(T)` as `T ↓ 0`. -/
theorem residual_entropy (FB : ℝ → ℝ) (hconc : ConcaveOn ℝ (Set.Ioi 0) FB)
    (hdiff : ∀ T, 0 < T → DifferentiableAt ℝ FB T) (m : ℝ)
    (hlow : ∀ T, 0 < T → m ≤ -deriv FB T) :
    ∃ s0 eB, m ≤ s0 ∧ Tendsto (fun T => -deriv FB T) (𝓝[>] 0) (𝓝 s0) ∧
      (∀ T, 0 < T → s0 ≤ -deriv FB T) ∧ MonotoneOn (fun T => -deriv FB T) (Set.Ioi 0) ∧
      Tendsto FB (𝓝[>] 0) (𝓝 eB) ∧
      (∀ T, 0 < T → FB T = eB - ∫ t in (0:ℝ)..T, -deriv FB t) ∧
      (fun T => FB T - (eB - T * s0)) =o[𝓝[>] 0] (fun T => T) := by
  set sB : ℝ → ℝ := fun T => -deriv FB T with hsB
  -- the entropy decreases upon cooling
  have hmono : MonotoneOn sB (Set.Ioi 0) :=
    (hconc.antitoneOn_deriv fun x hx => hdiff x hx).neg
  have hbdd : BddBelow (sB '' Set.Ioi 0) := ⟨m, by rintro _ ⟨t, ht, rfl⟩; exact hlow t ht⟩
  have hne : (sB '' Set.Ioi (0 : ℝ)).Nonempty := ⟨sB 1, 1, mem_Ioi.2 one_pos, rfl⟩
  have hs0lim : Tendsto sB (𝓝[>] 0) (𝓝 (sInf (sB '' Set.Ioi 0))) := hmono.tendsto_nhdsGT hbdd
  set s0 := sInf (sB '' Set.Ioi 0) with hs0
  have hms0 : m ≤ s0 := le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact hlow t ht)
  have hs0le : ∀ T, 0 < T → s0 ≤ sB T := fun T hT => csInf_le hbdd ⟨T, mem_Ioi.2 hT, rfl⟩
  -- the free energy is bounded below near zero temperature, hence converges
  have hFBlow : ∀ t ∈ Set.Ioo (0 : ℝ) 1, FB 1 - |m| ≤ FB t := by
    intro t ht
    have h1 := hconc.slope_le_deriv (mem_Ioi.2 ht.1) (mem_Ioi.2 one_pos) ht.2 (hdiff t ht.1)
    have h2 := hlow t ht.1
    rw [slope_def_field, div_le_iff₀ (by linarith [ht.2])] at h1
    have h3 : deriv FB t * (1 - t) ≤ -m * (1 - t) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [ht.2])
    have h4 : -m * (1 - t) ≤ |m| * 1 := by
      have : -m ≤ |m| := neg_le_abs m
      have h5 : -m * (1 - t) ≤ |m| * (1 - t) :=
        mul_le_mul_of_nonneg_right this (by linarith [ht.2])
      have h6 : |m| * (1 - t) ≤ |m| * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [ht.1]) (abs_nonneg m)
      linarith
    linarith
  obtain ⟨eB, heB⟩ := Thermo.concaveOn_exists_tendsto_nhdsGT_zero hconc one_pos hFBlow
  -- integrability of the entropy down to zero temperature
  have hint : ∀ T, 0 < T → IntervalIntegrable sB volume 0 T := fun T hT =>
    Thermo.intervalIntegrable_of_monotoneOn_Ioi hmono hlow hT
  -- Eq. (18), integral form
  have hFTC : ∀ T, 0 < T → FB T = eB - ∫ t in (0:ℝ)..T, sB t := by
    intro T hT
    have hint' : IntervalIntegrable (deriv FB) volume 0 T := by
      have h := (hint T hT).neg
      have he : (-sB) = deriv FB := by funext t; simp [hsB]
      rwa [he] at h
    have hcont : Tendsto FB (𝓝[<] T) (𝓝 (FB T)) :=
      ((hdiff T hT).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT
      (fun x hx => (hdiff x hx.1).hasDerivAt) hint' heB hcont
    have hneg : ∫ t in (0:ℝ)..T, sB t = -∫ t in (0:ℝ)..T, deriv FB t := by
      rw [← intervalIntegral.integral_neg]
    rw [hneg, key]
    ring
  refine ⟨s0, eB, hms0, hs0lim, hs0le, hmono, heB, hFTC, ?_⟩
  -- Eq. (18), `o(T)` form: `|F_B(T) - e_B + T s_B(0)| ≤ T (s_B(T) - s_B(0))`
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hev : ∀ᶠ T in 𝓝[>] (0 : ℝ), sB T < s0 + c :=
    hs0lim.eventually (eventually_lt_nhds (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with T hTc hT
  have hT : 0 < T := hT
  have hrew : FB T - (eB - T * s0) = -∫ t in (0:ℝ)..T, (sB t - s0) := by
    rw [intervalIntegral.integral_sub (hint T hT) intervalIntegrable_const,
      intervalIntegral.integral_const, hFTC T hT]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hrew, norm_neg]
  have hbound : ‖∫ t in (0:ℝ)..T, (sB t - s0)‖ ≤ (sB T - s0) * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le hT.le] at ht
    have h1 := hs0le t ht.1
    have h2 : sB t ≤ sB T := hmono (mem_Ioi.2 ht.1) (mem_Ioi.2 hT) ht.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  refine hbound.trans ?_
  rw [sub_zero, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg T)

/-! ### Entropy loss upon cooling: Eq. (4) -/

namespace Thermo

/-- The derivative of a function that is monotone on `(0, ∞)` is nonnegative there
(`C_B = T ∂_T s_B ≥ 0`). -/
theorem deriv_nonneg_of_monotoneOn_Ioi {s : ℝ → ℝ} (hmono : MonotoneOn s (Set.Ioi 0)) {x : ℝ}
    (hx : 0 < x) : 0 ≤ deriv s x := by
  have h := hmono.derivWithin_nonneg (x := x)
  rwa [derivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 hx)] at h

/-- Fundamental theorem of calculus for a monotone differentiable function on `(0, ∞)` with a
finite limit at `0⁺`: the derivative is integrable down to `0` and integrates to the total
increase.  No continuity of the derivative is assumed. -/
theorem integral_deriv_of_monotoneOn_Ioi (sB : ℝ → ℝ) (s0 T0 : ℝ) (hT0 : 0 < T0)
    (hdiff : ∀ T, 0 < T → DifferentiableAt ℝ sB T) (hmono : MonotoneOn sB (Set.Ioi 0))
    (hlim : Tendsto sB (𝓝[>] 0) (𝓝 s0)) :
    IntervalIntegrable (deriv sB) volume 0 T0 ∧ ∫ T in (0:ℝ)..T0, deriv sB T = sB T0 - s0 := by
  have hderiv : ∀ x ∈ Set.Ioo 0 T0, HasDerivAt sB (deriv sB x) x := fun x hx =>
    (hdiff x hx.1).hasDerivAt
  have hint : IntervalIntegrable (deriv sB) volume 0 T0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le]
    have hcont : ContinuousOn (Function.update sB 0 s0) (Set.Icc 0 T0) := by
      rw [continuousOn_update_iff, Icc_sdiff_left]
      refine ⟨fun z hz => (hdiff z hz.1).continuousAt.continuousWithinAt, fun _ => ?_⟩
      exact hlim.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
    refine intervalIntegral.integrableOn_deriv_of_nonneg hcont (fun x hx => ?_)
      (fun x hx => deriv_nonneg_of_monotoneOn_Ioi hmono hx.1)
    refine (hderiv x hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx.1] with y hy
    exact Function.update_of_ne (ne_of_gt hy) _ _
  refine ⟨hint, ?_⟩
  have hcontT : Tendsto sB (𝓝[<] T0) (𝓝 (sB T0)) :=
    ((hdiff T0 hT0).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT0 hderiv hint hlim hcontT

end Thermo

/-- **Eq. (4)**: the entropy lost on cooling from `T₀` equals `∫₀^{T₀} C_B(T)/T dT`, where
`C_B(T) = T ∂_T s_B(T)` is the boundary heat capacity, and it is nonnegative.  Here `sB` is the
boundary entropy (differentiable and monotone on `(0, ∞)`) and `s0` its zero-temperature limit.
The integrand `C_B/T` is written literally as `(T * deriv sB T) / T`; its integrability on
`(0, T₀]` is part of the conclusion. -/
theorem entropy_loss_integral (sB : ℝ → ℝ) (s0 T0 : ℝ) (hT0 : 0 < T0)
    (hdiff : ∀ T, 0 < T → DifferentiableAt ℝ sB T) (hmono : MonotoneOn sB (Set.Ioi 0))
    (hlim : Tendsto sB (𝓝[>] 0) (𝓝 s0)) :
    IntervalIntegrable (fun T => (T * deriv sB T) / T) MeasureTheory.volume 0 T0 ∧
      ∫ T in (0:ℝ)..T0, (T * deriv sB T) / T = sB T0 - s0 ∧ 0 ≤ sB T0 - s0 := by
  obtain ⟨hint, hval⟩ := Thermo.integral_deriv_of_monotoneOn_Ioi sB s0 T0 hT0 hdiff hmono hlim
  have heq : Set.EqOn (deriv sB) (fun T => (T * deriv sB T) / T) (Set.uIoc 0 T0) := by
    intro T hT
    rw [uIoc_of_le hT0.le] at hT
    exact (mul_div_cancel_left₀ _ (ne_of_gt hT.1)).symm
  refine ⟨hint.congr heq, ?_, ?_⟩
  · rw [← hval]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun T hT => (heq hT).symm)
  · have hmem : Set.Ioo 0 T0 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hT0
    have : s0 ≤ sB T0 := le_of_tendsto hlim (eventually_of_mem hmem fun t ht =>
      hmono (mem_Ioi.2 ht.1) (mem_Ioi.2 hT0) ht.2.le)
    linarith

/-- **Eq. (4)**, the full chain: if moreover `s_B ≥ m` at every temperature (Eq. (3), with
`m = -I⁽³⁾(1/2) - c`), then
`0 ≤ s_B(T₀) - s_B(0) = ∫₀^{T₀} C_B(T)/T dT ≤ s_B(T₀) - m`. -/
theorem entropy_loss_bounds (sB : ℝ → ℝ) (s0 T0 m : ℝ) (hT0 : 0 < T0)
    (hdiff : ∀ T, 0 < T → DifferentiableAt ℝ sB T) (hmono : MonotoneOn sB (Set.Ioi 0))
    (hlim : Tendsto sB (𝓝[>] 0) (𝓝 s0)) (hm : ∀ T, 0 < T → m ≤ sB T) :
    0 ≤ sB T0 - s0 ∧ sB T0 - s0 = ∫ T in (0:ℝ)..T0, (T * deriv sB T) / T ∧
      ∫ T in (0:ℝ)..T0, (T * deriv sB T) / T ≤ sB T0 - m := by
  obtain ⟨-, hval, hnonneg⟩ := entropy_loss_integral sB s0 T0 hT0 hdiff hmono hlim
  have hms0 : m ≤ s0 :=
    ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun t ht => hm t ht)
  refine ⟨hnonneg, hval.symm, ?_⟩
  rw [hval]
  linarith

/-! ### Sec. S2: the strip entropy subtraction, Eq. (1) from Eq. (8) -/

namespace Thermo

/-- Pointwise form of the argument of Sec. S2.  Let `g` be convex on `(0, ∞)` and differentiable
at `β₀`, and suppose `g(β) = a/β + J(β) + O(δ)` at the three points `β₀ - ε`, `β₀`, `β₀ + ε`
(`0 < ε ≤ β₀/2`).  Then the backward and forward difference quotients bracket `g'(β₀)`, and
`g'(β₀) + a/β₀²` (the derivative with the extensive term subtracted) lies between the backward
and forward difference quotients of `J`, up to the errors `O(|a| ε)` from the extensive term and
`O(δ/ε)` from the remainder. -/
theorem deriv_bracket_of_approx {g J : ℝ → ℝ} {a β₀ ε δ : ℝ} (hβ₀ : 0 < β₀) (hε : 0 < ε)
    (hε2 : ε ≤ β₀ / 2)
    (hconv : ConvexOn ℝ (Set.Ioi 0) g) (hdiff : DifferentiableAt ℝ g β₀)
    (h0 : |g β₀ - a / β₀ - J β₀| ≤ δ) (hp : |g (β₀ + ε) - a / (β₀ + ε) - J (β₀ + ε)| ≤ δ)
    (hm : |g (β₀ - ε) - a / (β₀ - ε) - J (β₀ - ε)| ≤ δ) :
    slope J β₀ (β₀ - ε) - 2 * (|a| * ε / β₀ ^ 3) - 2 * δ / ε ≤ deriv g β₀ + a / β₀ ^ 2 ∧
    deriv g β₀ + a / β₀ ^ 2 ≤ slope J β₀ (β₀ + ε) + |a| * ε / β₀ ^ 3 + 2 * δ / ε := by
  have hpos1 : 0 < β₀ - ε := by linarith
  have hpos2 : 0 < β₀ + ε := by linarith
  -- convexity: backward quotient ≤ derivative ≤ forward quotient
  have hU := hconv.deriv_le_slope (mem_Ioi.2 hβ₀) (mem_Ioi.2 hpos2) (by linarith) hdiff
  have hL := hconv.slope_le_deriv (mem_Ioi.2 hpos1) (mem_Ioi.2 hβ₀) (by linarith) hdiff
  have d1 : β₀ + ε - β₀ = ε := by ring
  have d2 : β₀ - (β₀ - ε) = ε := by ring
  have d3 : β₀ - ε - β₀ = -ε := by ring
  rw [slope_def_field] at hU hL
  rw [slope_def_field, slope_def_field, d1, d3]
  rw [d1] at hU
  rw [d2] at hL
  obtain ⟨h0l, h0u⟩ := abs_le.1 h0
  obtain ⟨hpl, hpu⟩ := abs_le.1 hp
  obtain ⟨hml, hmu⟩ := abs_le.1 hm
  have habs : a ≤ |a| := le_abs_self a
  have hnabs : 0 ≤ |a| := abs_nonneg a
  constructor
  · have e1 : (a / β₀ - a / (β₀ - ε)) / ε + a / β₀ ^ 2 = -(a * ε / (β₀ ^ 2 * (β₀ - ε))) := by
      field_simp
      ring
    have e2 : a * ε / (β₀ ^ 2 * (β₀ - ε)) ≤ 2 * (|a| * ε / β₀ ^ 3) := by
      calc a * ε / (β₀ ^ 2 * (β₀ - ε)) ≤ |a| * ε / (β₀ ^ 2 * (β₀ - ε)) := by gcongr
        _ ≤ |a| * ε / (β₀ ^ 2 * (β₀ / 2)) := by gcongr; linarith
        _ = 2 * (|a| * ε / β₀ ^ 3) := by field_simp
    have e3 : (J β₀ - J (β₀ - ε)) / ε - 2 * δ / ε + (a / β₀ - a / (β₀ - ε)) / ε
        ≤ (g β₀ - g (β₀ - ε)) / ε := by
      rw [← sub_div, ← add_div, div_le_div_iff_of_pos_right hε]
      linarith
    have e4 : (J (β₀ - ε) - J β₀) / (-ε) = (J β₀ - J (β₀ - ε)) / ε := by
      rw [div_neg, ← neg_div, neg_sub]
    rw [e4]
    linarith
  · have e1 : (a / (β₀ + ε) - a / β₀) / ε + a / β₀ ^ 2 = a * ε / (β₀ ^ 2 * (β₀ + ε)) := by
      field_simp
      ring
    have e2 : a * ε / (β₀ ^ 2 * (β₀ + ε)) ≤ |a| * ε / β₀ ^ 3 := by
      calc a * ε / (β₀ ^ 2 * (β₀ + ε)) ≤ |a| * ε / (β₀ ^ 2 * (β₀ + ε)) := by gcongr
        _ ≤ |a| * ε / (β₀ ^ 2 * β₀) := by gcongr; linarith
        _ = |a| * ε / β₀ ^ 3 := by ring
    have e3 : (g (β₀ + ε) - g β₀) / ε
        ≤ (J (β₀ + ε) - J β₀) / ε + 2 * δ / ε + (a / (β₀ + ε) - a / β₀) / ε := by
      rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hε]
      linarith
    linarith

end Thermo

/-- **Sec. S2: Eq. (1) follows from Eq. (8).**  `G L β = log Z(L,β)` (convex in `β`),
`J β = 2 log z_B(β)` (differentiable at `β₀`).  If
`log Z(L,β) = πcL/(6β) + 2 log z_B(β) + O(e^{-γL})` uniformly for `|β - β₀| < η`, then the strip
entropy `S_BB = (1 - β∂_β) log Z` minus the bulk entropy `(πc/3) L/β` converges, as `L → ∞` at
`β = β₀`, to `(1 - β∂_β) 2 log z_B = 2 s_B`.

The proof follows the paper: by convexity the forward and backward difference quotients of
`log Z` with step `ε = β₀(β₀/L)²` bracket its `β`-derivative; the errors from the extensive term
and from the remainder are `O(Lε) = O(1/L)` and `O(e^{-γL}/ε) = O(L² e^{-γL})`. -/
theorem strip_entropy_limit (G : ℝ → ℝ → ℝ) (J : ℝ → ℝ) (c β₀ : ℝ) (hβ₀ : 0 < β₀)
    (hconv : ∀ L, 0 < L → ConvexOn ℝ (Set.Ioi 0) (G L))
    (hdiff : ∀ L, 0 < L → DifferentiableAt ℝ (G L) β₀) (hJ : DifferentiableAt ℝ J β₀)
    (K γ η L₀ : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (happrox : ∀ L, L₀ ≤ L → ∀ β, |β - β₀| < η →
      |G L β - Real.pi * c * L / (6 * β) - J β| ≤ K * Real.exp (-(γ * L))) :
    Tendsto (fun L => (G L β₀ - β₀ * deriv (G L) β₀) - Real.pi * c / 3 * L / β₀) atTop
      (𝓝 (J β₀ - β₀ * deriv J β₀)) := by
  -- the step of the difference quotients of Sec. S2: `ε = β₀ (β₀/L)²`
  set ε : ℝ → ℝ := fun L => β₀ * (β₀ / L) ^ 2 with hεdef
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => β₀ / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h1.pow 2).const_mul β₀
  have hεpos : ∀ L, 0 < L → 0 < ε L := fun L hL => by positivity
  -- the error terms vanish as `L → ∞`
  have hγL : Tendsto (fun L : ℝ => γ * L) atTop atTop := tendsto_id.const_mul_atTop hγ
  have hδlim : Tendsto (fun L : ℝ => K * Real.exp (-(γ * L))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hγL).const_mul K
  have hδεlim : Tendsto (fun L : ℝ => 2 * K / β₀ ^ 3 * (L ^ 2 * Real.exp (-(γ * L))))
      atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hγL
    have h3 := h2.const_mul (2 * K / β₀ ^ 3 / γ ^ 2)
    rw [mul_zero] at h3
    refine h3.congr fun L => ?_
    simp only [Function.comp_apply]
    field_simp
  have hLinv : Tendsto (fun L : ℝ => |Real.pi * c / 6| / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  -- the difference quotients of `J` converge to `J'(β₀)`
  have hslope := hasDerivAt_iff_tendsto_slope.1 hJ.hasDerivAt
  have hplus : Tendsto (fun L => slope J β₀ (β₀ + ε L)) atTop (𝓝 (deriv J β₀)) := by
    refine hslope.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · simpa using (tendsto_const_nhds (x := β₀)).add hεlim
    · filter_upwards [eventually_gt_atTop 0] with L hL
      have := hεpos L hL
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      linarith
  have hminus : Tendsto (fun L => slope J β₀ (β₀ - ε L)) atTop (𝓝 (deriv J β₀)) := by
    refine hslope.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · simpa using (tendsto_const_nhds (x := β₀)).sub hεlim
    · filter_upwards [eventually_gt_atTop 0] with L hL
      have := hεpos L hL
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      linarith
  -- convexity brackets the derivative of `G L` (with the extensive term subtracted)
  have hbr : ∀ᶠ L in atTop,
      slope J β₀ (β₀ - ε L) - 2 * (|Real.pi * c / 6| / L)
          - 2 * K / β₀ ^ 3 * (L ^ 2 * Real.exp (-(γ * L)))
        ≤ deriv (G L) β₀ + Real.pi * c * L / 6 / β₀ ^ 2 ∧
      deriv (G L) β₀ + Real.pi * c * L / 6 / β₀ ^ 2
        ≤ slope J β₀ (β₀ + ε L) + |Real.pi * c / 6| / L
          + 2 * K / β₀ ^ 3 * (L ^ 2 * Real.exp (-(γ * L))) := by
    filter_upwards [eventually_ge_atTop L₀, eventually_gt_atTop 0,
      hεlim.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < β₀ / 2)),
      hεlim.eventually (eventually_lt_nhds hη)] with L h1 h2 h3 h4
    have hεL := hεpos L h2
    have ha : ∀ β, Real.pi * c * L / (6 * β) = Real.pi * c * L / 6 / β := fun β => by ring
    have h0 := happrox L h1 β₀ (by simpa using hη)
    have hp := happrox L h1 (β₀ + ε L) (by rw [add_sub_cancel_left, abs_of_pos hεL]; exact h4)
    have hm := happrox L h1 (β₀ - ε L)
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hεL]; exact h4)
    rw [ha] at h0 hp hm
    obtain ⟨hlo, hup⟩ :=
      Thermo.deriv_bracket_of_approx hβ₀ hεL h3 (hconv L h2) (hdiff L h2) h0 hp hm
    -- error from the extensive term: `O(L ε) = O(1/L)`
    have e1 : |Real.pi * c * L / 6| * ε L / β₀ ^ 3 = |Real.pi * c / 6| / L := by
      have : Real.pi * c * L / 6 = Real.pi * c / 6 * L := by ring
      rw [this, abs_mul, abs_of_pos h2]
      simp only [hεdef]
      field_simp
    -- error from the remainder: `O(e^{-γL}/ε) = O(L² e^{-γL})`
    have e2 : 2 * (K * Real.exp (-(γ * L))) / ε L
        = 2 * K / β₀ ^ 3 * (L ^ 2 * Real.exp (-(γ * L))) := by
      simp only [hεdef]
      field_simp
    rw [e1, e2] at hlo hup
    exact ⟨hlo, hup⟩
  have hD : Tendsto (fun L => deriv (G L) β₀ + Real.pi * c * L / 6 / β₀ ^ 2) atTop
      (𝓝 (deriv J β₀)) := by
    have hlo := (hminus.sub (hLinv.const_mul 2)).sub hδεlim
    have hup := (hplus.add hLinv).add hδεlim
    simp only [mul_zero, sub_zero, add_zero] at hlo hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
      (hbr.mono fun L h => h.1) (hbr.mono fun L h => h.2)
  -- the value of `G L` at `β₀`
  have hE : Tendsto (fun L => G L β₀ - Real.pi * c * L / (6 * β₀) - J β₀) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hδlim
    filter_upwards [eventually_ge_atTop L₀] with L hL
    rw [Real.norm_eq_abs]
    exact happrox L hL β₀ (by simpa using hη)
  -- assemble: `(1 - β∂_β)(πcL/(6β)) = πcL/(3β)`
  have hfin := (hE.add_const (J β₀)).sub (hD.const_mul β₀)
  rw [zero_add] at hfin
  refine hfin.congr fun L => ?_
  field_simp
  ring

/-! ### Sanity checks: the hypotheses of the interface theorems are jointly satisfiable

Model: a conformal boundary with `F_B(T) = e_B - T s` (`s = log g`), a strip free energy
`F_BB(T) = 2 (e_B - T |s|)`, an entropy `s_B(T) = s + k T` (`k ≥ 0`, a linear heat capacity), and
`log Z(L,β) = πcL/(6β) + j` (`c ≥ 0`). -/

namespace Thermo

/-- An affine function is concave. -/
theorem concaveOn_affine (e s : ℝ) : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun T : ℝ => e - T * s) := by
  refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [smul_eq_mul]
  ring

/-- The entropy `-F_B'` of the conformal-boundary model `F_B(T) = e - T s` is `s`. -/
theorem deriv_affine (e s T : ℝ) : deriv (fun T : ℝ => e - T * s) T = -s := by
  simp

/-- `β ↦ a/(6β) + j` is convex on `(0, ∞)` for `a ≥ 0`. -/
theorem convexOn_const_div_add {a : ℝ} (ha : 0 ≤ a) (j : ℝ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun β : ℝ => a / (6 * β) + j) := by
  have h1 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun x : ℝ => x ^ (-1 : ℤ) := convexOn_zpow (-1)
  have h2 := (h1.smul (by positivity : (0 : ℝ) ≤ a / 6)).add_const j
  have he : (fun β : ℝ => a / (6 * β) + j)
      = ((fun x : ℝ => (a / 6) • x ^ (-1 : ℤ)) + fun _ => j) := by
    funext β
    simp only [Pi.add_apply, smul_eq_mul, zpow_neg_one]
    ring
  rw [he]
  exact h2

end Thermo

/-- Sanity check for `tangent_bracket`: a conformal boundary. -/
example (e s : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ eB, Tendsto (fun T : ℝ => e - T * s) (𝓝[>] 0) (𝓝 eB) ∧
      2 * (e - T * |s|) / 2 ≤ eB ∧
      eB ≤ (e - T * s) + T * (-deriv (fun T : ℝ => e - T * s) T) :=
  tangent_bracket (fun T => e - T * s) (fun T => 2 * (e - T * |s|)) (Thermo.concaveOn_affine e s)
    (fun x _ y _ hxy => by
      have h : x * |s| ≤ y * |s| := mul_le_mul_of_nonneg_right hxy (abs_nonneg s)
      beta_reduce
      linarith)
    (fun T hT => by
      have h : T * s ≤ T * |s| := mul_le_mul_of_nonneg_left (le_abs_self s) hT.le
      linarith)
    hT (by fun_prop)

/-- Sanity check for `residual_entropy`: a conformal boundary, with `m = s`. -/
example (e s : ℝ) :
    ∃ s0 eB, s ≤ s0 ∧ Tendsto (fun T => -deriv (fun T : ℝ => e - T * s) T) (𝓝[>] 0) (𝓝 s0) ∧
      (∀ T, 0 < T → s0 ≤ -deriv (fun T : ℝ => e - T * s) T) ∧
      MonotoneOn (fun T => -deriv (fun T : ℝ => e - T * s) T) (Set.Ioi 0) ∧
      Tendsto (fun T : ℝ => e - T * s) (𝓝[>] 0) (𝓝 eB) ∧
      (∀ T, 0 < T → e - T * s = eB - ∫ t in (0:ℝ)..T, -deriv (fun T : ℝ => e - T * s) t) ∧
      (fun T => e - T * s - (eB - T * s0)) =o[𝓝[>] 0] (fun T => T) :=
  residual_entropy (fun T => e - T * s) (Thermo.concaveOn_affine e s) (fun T _ => by fun_prop) s
    (fun T _ => by rw [Thermo.deriv_affine, neg_neg])

/-- Sanity check for `entropy_loss_integral`: `s_B(T) = s + k T` with `k ≥ 0`. -/
example (s k T0 : ℝ) (hk : 0 ≤ k) (hT0 : 0 < T0) :
    IntervalIntegrable (fun T => (T * deriv (fun T : ℝ => s + k * T) T) / T) volume 0 T0 ∧
      ∫ T in (0:ℝ)..T0, (T * deriv (fun T : ℝ => s + k * T) T) / T = (s + k * T0) - s ∧
      0 ≤ (s + k * T0) - s :=
  entropy_loss_integral (fun T => s + k * T) s T0 hT0 (fun T _ => by fun_prop)
    (fun x _ y _ hxy => by
      have h : k * x ≤ k * y := mul_le_mul_of_nonneg_left hxy hk
      beta_reduce
      linarith)
    (by
      have h : Tendsto (fun T : ℝ => s + k * T) (𝓝 0) (𝓝 (s + k * 0)) :=
        (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
      rw [mul_zero, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds)

/-- Sanity check for `strip_entropy_limit`: `log Z(L,β) = πcL/(6β) + j` exactly (`c ≥ 0`). -/
example (c j β₀ : ℝ) (hc : 0 ≤ c) (hβ₀ : 0 < β₀) :
    Tendsto (fun L => ((Real.pi * c * L / (6 * β₀) + j)
        - β₀ * deriv (fun β : ℝ => Real.pi * c * L / (6 * β) + j) β₀) - Real.pi * c / 3 * L / β₀)
      atTop (𝓝 (j - β₀ * deriv (fun _ : ℝ => j) β₀)) :=
  strip_entropy_limit (fun L β => Real.pi * c * L / (6 * β) + j) (fun _ => j) c β₀ hβ₀
    (fun L hL => Thermo.convexOn_const_div_add (by positivity) j)
    (fun L _ => by
      have h6 : (6 : ℝ) * β₀ ≠ 0 := by positivity
      fun_prop (disch := assumption))
    (differentiableAt_const _) 0 1 1 0 one_pos one_pos
    (fun L _ β _ => by simp)

end ImpurityBound

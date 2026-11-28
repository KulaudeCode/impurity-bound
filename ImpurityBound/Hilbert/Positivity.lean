import Mathlib

/-!
# Reflection positivity, Cauchy–Schwarz and Jensen: Eqs. (15) and (16)

This file formalizes the functional-analytic content of the paragraph around Eqs. (15)–(16) of
"Bulk Entanglement Bounds Quantum Impurity Entropy from Below"
(section *Bounding the vacuum amplitude with three replicas*):

> "Writing `Θ` for the antilinear reflection, `⟨ψ_u|P(Θv, w)⟩` is therefore a positive
> semidefinite form.  Its vacuum entry is `a₀(u)*`, so `a₀(u)` is real and nonnegative.  For unit
> `v`, Cauchy–Schwarz gives
> `|⟨ψ_u|P(|0⟩, v)⟩|² ≤ a₀(u) ‖P‖_HS`.   (15)
> Filling one hole with the vacuum leaves an annulus.  In suitable disk coordinates its transfer
> operator is `P(|0⟩, v) = U r^D v` […].  Maximizing the left-hand side of Eq. (15) over unit `v`
> and applying Jensen's inequality to the spectral measure of `D` gives
> `a₀(u) ‖P‖_HS ≥ ‖r^D U† ψ_u‖² ≥ r^{2⟨D⟩_{U†ψ_u}} > 0`.   (16)"

The physical input (reflection positivity of `(v, w) ↦ ⟨ψ_u|P(Θv, w)⟩`, the norm bound on `P`,
the form of the vacuum-filled annulus) enters only as *hypotheses*; everything proved here is
pure mathematics.

## Main statements

* `psd_conj_symm` : a sesquilinear form on a complex vector space whose diagonal values are real
  is Hermitian (polarization).
* `psd_cauchy_schwarz` : Cauchy–Schwarz for a positive semidefinite sesquilinear form,
  `|K(v, w)|² ≤ K(v, v) K(w, w)`.  No Hermitian symmetry is assumed: it is derived.
* `reflectionForm ψ Θ P v w = ⟨ψ|P(Θ v, w)⟩` : the reflection form, with its sesquilinearity
  lemmas and `reflectionForm_conj_symm`.
* `reflection_positivity_cauchy_schwarz` : Eq. (15),
  `|⟨ψ|P(Ω, v)⟩|² ≤ ⟨ψ|Ω⟩ · N ‖ψ‖ ‖v‖²` (for unit `ψ`, `v` this is `≤ a₀ N`).
* `reflection_positivity_bound` : "its vacuum entry is real and nonnegative" and the first
  inequality of Eq. (16), `‖A† ψ‖² ≤ ⟨ψ|Ω⟩ · N ‖ψ‖`, where `A = P(Ω, ·)` is the transfer
  operator of the vacuum-filled annulus (`A = U r^D`, so `A† ψ = r^D U† ψ`).
* `reflection_positivity_bound_sharp` : the hypotheses of `reflection_positivity_bound` are
  satisfiable and its inequality is attained (one-dimensional model), so the statement is neither
  vacuous nor improvable by a constant.
* `jensen_exp_weighted` : Jensen's inequality for the exponential and a summable family of
  nonnegative weights, `W e^{-t E/W} ≤ ∑ᵢ e^{-tΔᵢ} pᵢ` with `W = ∑ pᵢ`, `E = ∑ Δᵢ pᵢ`.
* `jensen_spectral` : the second inequality of Eq. (16) for the spectral measure
  `i ↦ |⟨bᵢ|φ⟩|²` of `D` in a (not necessarily normalized) vector `φ ≠ 0`:
  `‖φ‖² e^{-2s⟨D⟩_φ} ≤ ∑ᵢ e^{-2sΔᵢ} |⟨bᵢ|φ⟩|² (= ‖e^{-sD}φ‖²)`, with
  `⟨D⟩_φ = (∑ᵢ Δᵢ |⟨bᵢ|φ⟩|²)/‖φ‖²`.
* `jensen_spectral_of_norm_eq_one` : the same for a unit vector, literally
  `‖r^D φ‖² ≥ r^{2⟨D⟩_φ}` with `r = e^{-s}`; `tsum_exp_neg_mul_norm_sq_inner_pos` is the final
  "`> 0`" of Eq. (16).
* `reflection_positivity_jensen` : the whole chain of Eq. (16) in one statement,
  `‖φ‖² e^{-2s⟨D⟩_φ} ≤ ⟨ψ|Ω⟩ · N ‖ψ‖` whenever `A† ψ = e^{-sD} φ`, together with the consequence
  `⟨ψ|Ω⟩ > 0` ("reflection positivity gives `a₀(u) > 0`").

## Implementation notes

* Inner products follow Mathlib's convention: `⟪x, y⟫_ℂ` is conjugate-linear in `x` and linear in
  `y`, like the physicists' `⟨x|y⟩`.  The paper's `a₀(u) = ⟨0|ψ_u⟩` therefore appears through its
  complex conjugate `⟪ψ, Ω⟫_ℂ = a₀(u)*`, exactly as in the sentence "its vacuum entry is `a₀(u)*`".
* The state `ψ` is *not* assumed to be normalized.  For `‖ψ‖ = 1` the right-hand sides
  `⟨ψ|Ω⟩ · N · ‖ψ‖` reduce to the paper's `a₀(u) ‖P‖_HS` (with `N` any bound on the trilinear
  amplitude, e.g. the Hilbert–Schmidt norm of `P`).
* The right-hand side of `jensen_spectral` is `‖e^{-sD} φ‖²` by Parseval's identity; this
  identification is `ImpurityBound.norm_sq_expNegD_eq_tsum` in `ImpurityBound.Hilbert.Diagonal`.
  The present file only imports Mathlib, so the statement is phrased with the spectral sum.
* The hypotheses `0 ≤ Δ i` and `0 ≤ s` of `jensen_spectral` guarantee that the spectral sum on
  the right converges (`summable_exp_neg_mul_norm_sq_inner`); the underlying inequality
  `jensen_exp_weighted` needs no sign conditions on `Δ` or `t`, only that convergence.
-/

open scoped InnerProductSpace ComplexConjugate

namespace ImpurityBound

/-! ### Positive semidefinite sesquilinear forms -/

section SesquilinearForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Expansion of the quadratic form of a sesquilinear form `K` (conjugate-linear in the first
argument, linear in the second) along the line `v + z • w`:
`K(v + z w, v + z w) = K(v,v) + z K(v,w) + z̄ K(w,v) + |z|² K(w,w)`. -/
theorem sesq_add_smul_self (K : V → V → ℂ)
    (hadd₁ : ∀ u v w, K (u + v) w = K u w + K v w)
    (hsmul₁ : ∀ (a : ℂ) v w, K (a • v) w = (starRingEnd ℂ) a * K v w)
    (hadd₂ : ∀ u v w, K u (v + w) = K u v + K u w)
    (hsmul₂ : ∀ (a : ℂ) v w, K v (a • w) = a * K v w) (z : ℂ) (v w : V) :
    K (v + z • w) (v + z • w)
      = K v v + z * K v w + (starRingEnd ℂ) z * K w v + (starRingEnd ℂ) z * z * K w w := by
  rw [hadd₁, hadd₂, hadd₂, hsmul₁, hsmul₁, hsmul₂, hsmul₂]
  ring

/-- **Polarization**: a sesquilinear form on a complex vector space (conjugate-linear in the
first argument, linear in the second) whose diagonal values `K v v` are all real is Hermitian,
`K(w, v) = conj K(v, w)`.  In particular this holds for positive semidefinite forms, so Hermitian
symmetry need not be assumed in `psd_cauchy_schwarz`. -/
theorem psd_conj_symm (K : V → V → ℂ)
    (hadd₁ : ∀ u v w, K (u + v) w = K u w + K v w)
    (hsmul₁ : ∀ (a : ℂ) v w, K (a • v) w = (starRingEnd ℂ) a * K v w)
    (hadd₂ : ∀ u v w, K u (v + w) = K u v + K u w)
    (hsmul₂ : ∀ (a : ℂ) v w, K v (a • w) = a * K v w)
    (hreal : ∀ v, (K v v).im = 0) (v w : V) :
    K w v = (starRingEnd ℂ) (K v w) := by
  -- `K(v + w, v + w)` and `K(v + i w, v + i w)` are real
  have h1 := hreal (v + (1 : ℂ) • w)
  have h2 := hreal (v + Complex.I • w)
  rw [sesq_add_smul_self K hadd₁ hsmul₁ hadd₂ hsmul₂] at h1 h2
  have hv := hreal v
  have hw := hreal w
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, hv, hw] at h1 h2
  apply Complex.ext
  · rw [Complex.conj_re]; linarith
  · rw [Complex.conj_im]; linarith

/-- **Cauchy–Schwarz for a positive semidefinite sesquilinear form** on a complex vector space.
`K` is conjugate-linear in the first and linear in the second argument, and `K v v` is a
nonnegative real for all `v`.  Then `|K(v, w)|² ≤ K(v, v) K(w, w)`.

Hermitian symmetry is not assumed; it follows from positivity by polarization
(`psd_conj_symm`).  No definiteness is assumed either (`K v v = 0` is allowed for `v ≠ 0`).
This is the inequality used for the reflection-positive form `⟨ψ_u|P(Θv, w)⟩` in Eq. (15). -/
theorem psd_cauchy_schwarz (K : V → V → ℂ)
    (hadd₁ : ∀ u v w, K (u + v) w = K u w + K v w)
    (hsmul₁ : ∀ (a : ℂ) v w, K (a • v) w = (starRingEnd ℂ) a * K v w)
    (hadd₂ : ∀ u v w, K u (v + w) = K u v + K u w)
    (hsmul₂ : ∀ (a : ℂ) v w, K v (a • w) = a * K v w)
    (hpos : ∀ v, 0 ≤ (K v v).re ∧ (K v v).im = 0) (v w : V) :
    ‖K v w‖ ^ 2 ≤ (K v v).re * (K w w).re := by
  have hsymm := psd_conj_symm K hadd₁ hsmul₁ hadd₂ hsmul₂ (fun u => (hpos u).2) v w
  obtain ⟨ha, -⟩ := hpos v
  obtain ⟨-, hc'⟩ := hpos w
  have hB : ‖K v w‖ ^ 2 = (K v w).re ^ 2 + (K v w).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  -- with `B = |K(v,w)|²`: the quadratic `t ↦ B K(w,w) t² - 2 B t + K(v,v)` is the value of the
  -- quadratic form at `v - t conj(K(v,w)) w`, hence nonnegative
  have key : ∀ t : ℝ, 0 ≤ ‖K v w‖ ^ 2 * (K w w).re * (t * t) + (-2 * ‖K v w‖ ^ 2) * t
      + (K v v).re := by
    intro t
    have h := (hpos (v + (((-t : ℝ) : ℂ) * (starRingEnd ℂ) (K v w)) • w)).1
    rw [sesq_add_smul_self K hadd₁ hsmul₁ hadd₂ hsmul₂, hsymm] at h
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, map_mul, hc'] at h
    rw [hB]
    nlinarith [h]
  -- so its discriminant is nonpositive
  have hd := discrim_le_zero key
  rw [discrim] at hd
  have hBnn : 0 ≤ ‖K v w‖ ^ 2 := by positivity
  rcases hBnn.eq_or_lt with h0 | hBpos
  · rw [← h0]
    exact mul_nonneg ha (hpos w).1
  · nlinarith

end SesquilinearForm

/-! ### The reflection form and Eq. (15) -/

section Reflection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The reflection form `K(v, w) = ⟨ψ|P(Θ v, w)⟩` of the paper: `P(v, w)` is the state on the
outer circle of the disk with two holes when `v`, `w` are inserted in the holes, `Θ` is the
antilinear reflection through a diameter (it exchanges the two holes), and `ψ` is the state
prepared on the outer circle. -/
noncomputable def reflectionForm (ψ : H) (Θ : H →ₗᵢ⋆[ℂ] H) (P : H →ₗ[ℂ] H →ₗ[ℂ] H)
    (v w : H) : ℂ := ⟪ψ, P (Θ v) w⟫_ℂ

/-- The reflection form is additive in its first argument. -/
theorem reflectionForm_add_left (ψ : H) (Θ : H →ₗᵢ⋆[ℂ] H) (P : H →ₗ[ℂ] H →ₗ[ℂ] H)
    (u v w : H) :
    reflectionForm ψ Θ P (u + v) w = reflectionForm ψ Θ P u w + reflectionForm ψ Θ P v w := by
  simp only [reflectionForm, map_add, LinearMap.add_apply, inner_add_right]

/-- The reflection form is conjugate-homogeneous in its first argument (`Θ` is antilinear). -/
theorem reflectionForm_smul_left (ψ : H) (Θ : H →ₗᵢ⋆[ℂ] H) (P : H →ₗ[ℂ] H →ₗ[ℂ] H)
    (a : ℂ) (v w : H) :
    reflectionForm ψ Θ P (a • v) w = (starRingEnd ℂ) a * reflectionForm ψ Θ P v w := by
  simp only [reflectionForm, map_smulₛₗ, LinearMap.smul_apply, inner_smul_right,
    RingHom.id_apply]

/-- The reflection form is additive in its second argument. -/
theorem reflectionForm_add_right (ψ : H) (Θ : H →ₗᵢ⋆[ℂ] H) (P : H →ₗ[ℂ] H →ₗ[ℂ] H)
    (u v w : H) :
    reflectionForm ψ Θ P u (v + w) = reflectionForm ψ Θ P u v + reflectionForm ψ Θ P u w := by
  simp only [reflectionForm, map_add, inner_add_right]

/-- The reflection form is homogeneous in its second argument. -/
theorem reflectionForm_smul_right (ψ : H) (Θ : H →ₗᵢ⋆[ℂ] H) (P : H →ₗ[ℂ] H →ₗ[ℂ] H)
    (a : ℂ) (v w : H) :
    reflectionForm ψ Θ P v (a • w) = a * reflectionForm ψ Θ P v w := by
  simp only [reflectionForm, map_smul, inner_smul_right]

/-- If the diagonal values `⟨ψ|P(Θ v, v)⟩` are real (in particular under reflection positivity),
the reflection form is Hermitian: `⟨ψ|P(Θ w, v)⟩ = conj ⟨ψ|P(Θ v, w)⟩`. -/
theorem reflectionForm_conj_symm (ψ : H) (Θ : H →ₗᵢ⋆[ℂ] H) (P : H →ₗ[ℂ] H →ₗ[ℂ] H)
    (hreal : ∀ v, (⟪ψ, P (Θ v) v⟫_ℂ).im = 0) (v w : H) :
    ⟪ψ, P (Θ w) v⟫_ℂ = (starRingEnd ℂ) ⟪ψ, P (Θ v) w⟫_ℂ :=
  psd_conj_symm (reflectionForm ψ Θ P) (reflectionForm_add_left ψ Θ P)
    (reflectionForm_smul_left ψ Θ P) (reflectionForm_add_right ψ Θ P)
    (reflectionForm_smul_right ψ Θ P) hreal v w

/-- **Eq. (15)**: Cauchy–Schwarz for the reflection-positive form `⟨ψ|P(Θ v, w)⟩`.

Hypotheses: `Θ` is an antilinear isometry fixing the vacuum `Ω`; the trilinear amplitude is
bounded, `|⟨φ|P(v, w)⟩| ≤ N ‖φ‖ ‖v‖ ‖w‖` (Eq. (14): `N = ‖P‖_HS ≤ e^{I⁽³⁾(1/2)}`); filling both
holes with vacua leaves a disk, `P(Ω, Ω) = Ω`; and reflection positivity, `⟨ψ|P(Θ v, v)⟩ ≥ 0`.
Conclusion: `|⟨ψ|P(Ω, v)⟩|² ≤ ⟨ψ|Ω⟩ · N ‖ψ‖ ‖v‖²`.  For unit vectors `ψ = ψ_u` and `v` this is
the paper's `|⟨ψ_u|P(|0⟩, v)⟩|² ≤ a₀(u) ‖P‖_HS`. -/
theorem reflection_positivity_cauchy_schwarz (Ω ψ : H)
    (Θ : H →ₗᵢ⋆[ℂ] H) (hΘ : Θ Ω = Ω)
    (P : H →ₗ[ℂ] H →ₗ[ℂ] H) (N : ℝ)
    (hP : ∀ φ v w, ‖⟪φ, P v w⟫_ℂ‖ ≤ N * ‖φ‖ * ‖v‖ * ‖w‖)
    (hPΩ : P Ω Ω = Ω)
    (hrp : ∀ v, 0 ≤ (⟪ψ, P (Θ v) v⟫_ℂ).re ∧ (⟪ψ, P (Θ v) v⟫_ℂ).im = 0) (v : H) :
    ‖⟪ψ, P Ω v⟫_ℂ‖ ^ 2 ≤ (⟪ψ, Ω⟫_ℂ).re * (N * ‖ψ‖ * ‖v‖ ^ 2) := by
  have hcs := psd_cauchy_schwarz (reflectionForm ψ Θ P) (reflectionForm_add_left ψ Θ P)
    (reflectionForm_smul_left ψ Θ P) (reflectionForm_add_right ψ Θ P)
    (reflectionForm_smul_right ψ Θ P) hrp Ω v
  simp only [reflectionForm, hΘ, hPΩ] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · calc (⟪ψ, P (Θ v) v⟫_ℂ).re ≤ ‖⟪ψ, P (Θ v) v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ N * ‖ψ‖ * ‖Θ v‖ * ‖v‖ := hP ψ (Θ v) v
      _ = N * ‖ψ‖ * ‖v‖ ^ 2 := by rw [Θ.norm_map]; ring
  · have h := (hrp Ω).1
    rwa [hΘ, hPΩ] at h

/-- **Eq. (15) and the maximization over `v` in Eq. (16)**, abstractly.

`P` maps the states in the two inner holes to the state on the outer circle, `Θ` is the
antiunitary reflection, `N` bounds the trilinear amplitude (Eq. (14)), and `A = P(Ω, ·)` is the
transfer operator of the vacuum-filled annulus (`A = U r^D` in the paper), which preserves the
vacuum.  Reflection positivity of `(v, w) ↦ ⟨ψ|P(Θ v, w)⟩` then gives:

* the vacuum entry `⟨ψ|Ω⟩` of the form is real and nonnegative
  ("its vacuum entry is `a₀(u)*`, so `a₀(u)` is real and nonnegative");
* `‖A† ψ‖² ≤ ⟨ψ|Ω⟩ · N · ‖ψ‖`, i.e. for a unit vector `ψ = ψ_u` the first inequality
  `a₀(u) ‖P‖_HS ≥ ‖r^D U† ψ_u‖²` of Eq. (16).

`ψ` need not be normalized. -/
theorem reflection_positivity_bound [CompleteSpace H] (Ω ψ : H) (hΩ : ‖Ω‖ = 1)
    (Θ : H →ₗᵢ⋆[ℂ] H) (hΘ : Θ Ω = Ω)
    (P : H →ₗ[ℂ] H →ₗ[ℂ] H) (N : ℝ)
    (hP : ∀ φ v w, ‖⟪φ, P v w⟫_ℂ‖ ≤ N * ‖φ‖ * ‖v‖ * ‖w‖)
    (A : H →L[ℂ] H) (hA : ∀ v, P Ω v = A v) (hAΩ : A Ω = Ω)
    (hrp : ∀ v, 0 ≤ (⟪ψ, P (Θ v) v⟫_ℂ).re ∧ (⟪ψ, P (Θ v) v⟫_ℂ).im = 0) :
    (⟪ψ, Ω⟫_ℂ).im = 0 ∧ 0 ≤ (⟪ψ, Ω⟫_ℂ).re ∧
      ‖ContinuousLinearMap.adjoint A ψ‖ ^ 2 ≤ (⟪ψ, Ω⟫_ℂ).re * N * ‖ψ‖ := by
  have hPΩ : P Ω Ω = Ω := by rw [hA, hAΩ]
  -- the vacuum entry of the form is `⟨ψ|Ω⟩`
  have hvac := hrp Ω
  rw [hΘ, hPΩ] at hvac
  -- `N ≥ 0` (in fact `N ≥ 1`), from the vacuum-to-vacuum amplitude
  have hN : 0 ≤ N := by
    have h := hP Ω Ω Ω
    rw [hPΩ, hΩ, mul_one, mul_one, mul_one] at h
    exact (norm_nonneg _).trans h
  refine ⟨hvac.2, hvac.1, ?_⟩
  -- Eq. (15) at the maximizer `v = A† ψ`
  have h := reflection_positivity_cauchy_schwarz Ω ψ Θ hΘ P N hP hPΩ hrp
    (ContinuousLinearMap.adjoint A ψ)
  rw [hA, ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
    norm_pow] at h
  simp only [RCLike.norm_ofReal, abs_norm] at h
  set n := ‖ContinuousLinearMap.adjoint A ψ‖ ^ 2 with hn
  have hn0 : 0 ≤ n := by positivity
  rcases hn0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg hvac.1 hN) (norm_nonneg _)
  · have h' : n * n ≤ ((⟪ψ, Ω⟫_ℂ).re * N * ‖ψ‖) * n := by
      calc n * n = n ^ 2 := by ring
        _ ≤ (⟪ψ, Ω⟫_ℂ).re * (N * ‖ψ‖ * n) := h
        _ = _ := by ring
    exact le_of_mul_le_mul_right h' hpos

end Reflection

/-! ### A one-dimensional model: the hypotheses are consistent and the bound is attained -/

section Model

/-- Complex conjugation as an antilinear isometry of `ℂ` (the reflection `Θ` of the
one-dimensional model below). -/
noncomputable def conjAntilinearIsometry : ℂ →ₗᵢ⋆[ℂ] ℂ where
  toFun := starRingEnd ℂ
  map_add' := map_add _
  map_smul' := fun a z => by simp
  norm_map' := fun z => by simp

@[simp]
theorem conjAntilinearIsometry_apply (z : ℂ) :
    conjAntilinearIsometry z = (starRingEnd ℂ) z := rfl

/-- **Non-vacuity and sharpness of `reflection_positivity_bound`.**  On the one-dimensional
Hilbert space `ℂ` with `Ω = ψ = 1`, `Θ` = complex conjugation, `P(v, w) = v w`, `N = 1` and
`A = id`, all hypotheses of `reflection_positivity_bound` hold and its inequality is an
equality: `‖A† ψ‖² = ⟨ψ|Ω⟩ · N · ‖ψ‖`. -/
theorem reflection_positivity_bound_sharp :
    ∃ (Ω ψ : ℂ) (Θ : ℂ →ₗᵢ⋆[ℂ] ℂ) (P : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) (N : ℝ) (A : ℂ →L[ℂ] ℂ),
      ‖Ω‖ = 1 ∧ Θ Ω = Ω ∧ (∀ φ v w, ‖⟪φ, P v w⟫_ℂ‖ ≤ N * ‖φ‖ * ‖v‖ * ‖w‖) ∧
      (∀ v, P Ω v = A v) ∧ A Ω = Ω ∧
      (∀ v, 0 ≤ (⟪ψ, P (Θ v) v⟫_ℂ).re ∧ (⟪ψ, P (Θ v) v⟫_ℂ).im = 0) ∧
      ‖ContinuousLinearMap.adjoint A ψ‖ ^ 2 = (⟪ψ, Ω⟫_ℂ).re * N * ‖ψ‖ := by
  refine ⟨1, 1, conjAntilinearIsometry, LinearMap.mul ℂ ℂ, 1, ContinuousLinearMap.id ℂ ℂ,
    by simp, by simp, fun φ v w => ?_, fun v => by simp, by simp, fun v => ?_, ?_⟩
  · simp [mul_comm, mul_assoc, mul_left_comm]
  · have h : (starRingEnd ℂ) v * v = ((Complex.normSq v : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    simp [h, Complex.normSq_nonneg]
  · rw [ContinuousLinearMap.adjoint_id]
    simp

end Model

/-! ### Jensen's inequality for the spectral measure of `D`: Eq. (16) -/

section Jensen

/-- **Jensen's inequality for the exponential and a discrete positive measure.**
Let `p i ≥ 0` be weights with total mass `W = ∑ᵢ pᵢ ≠ 0`, and let `Δ` have finite first moment
`E = ∑ᵢ Δᵢ pᵢ`.  If the Laplace sum `∑ᵢ e^{-tΔᵢ} pᵢ` converges, then
`W e^{-t E / W} ≤ ∑ᵢ e^{-tΔᵢ} pᵢ`.

Proof: `e^x ≥ 1 + x` at `x = -t(Δᵢ - m)`, `m = E/W`, summed against the weights.  No sign
condition on `Δ` or `t` is needed. -/
theorem jensen_exp_weighted {ι : Type*} (p Δ : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {W : ℝ}
    (hW : HasSum p W) (hW0 : W ≠ 0) (t : ℝ)
    (hE : Summable (fun i => Δ i * p i))
    (hS : Summable (fun i => Real.exp (-(t * Δ i)) * p i)) :
    W * Real.exp (-(t * ((∑' i, Δ i * p i) / W))) ≤ ∑' i, Real.exp (-(t * Δ i)) * p i := by
  set E := ∑' i, Δ i * p i with hEdef
  set m := E / W with hm
  have hEm : E - m * W = 0 := by rw [hm]; field_simp; ring
  -- the minorant `e^{-tm} (pᵢ - t (Δᵢ pᵢ - m pᵢ))` sums to `e^{-tm} W`
  have hlow : HasSum (fun i => Real.exp (-(t * m)) * (p i - t * (Δ i * p i - m * p i)))
      (Real.exp (-(t * m)) * (W - t * (E - m * W))) :=
    (hW.sub ((hE.hasSum.sub (hW.mul_left m)).mul_left t)).mul_left _
  have hval : Real.exp (-(t * m)) * (W - t * (E - m * W)) = W * Real.exp (-(t * m)) := by
    rw [hEm]; ring
  rw [hval] at hlow
  refine hasSum_le (fun i => ?_) hlow hS.hasSum
  have h1 : -(t * (Δ i - m)) + 1 ≤ Real.exp (-(t * (Δ i - m))) := Real.add_one_le_exp _
  have h2 : Real.exp (-(t * Δ i)) = Real.exp (-(t * m)) * Real.exp (-(t * (Δ i - m))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc p i - t * (Δ i * p i - m * p i) = (-(t * (Δ i - m)) + 1) * p i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (hp i)

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Parseval's identity in a Hilbert basis (private copy; the public statement is
`ImpurityBound.hasSum_norm_sq_inner` in `ImpurityBound.Hilbert.Diagonal`). -/
private theorem hasSum_norm_sq_inner_basis (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by simp) (b.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using h

/-- For `Δ ≥ 0` and `s ≥ 0` the spectral sum `∑ᵢ e^{-2sΔᵢ} |⟨bᵢ|φ⟩|²` (`= ‖e^{-sD}φ‖²`)
converges. -/
theorem summable_exp_neg_mul_norm_sq_inner (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ)
    (hΔ : ∀ i, 0 ≤ Δ i) (φ : H) (s : ℝ) (hs : 0 ≤ s) :
    Summable (fun i => Real.exp (-(2 * s * Δ i)) * ‖⟪b i, φ⟫_ℂ‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    (hasSum_norm_sq_inner_basis b φ).summable
  have h : Real.exp (-(2 * s * Δ i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg zero_le_two hs) (hΔ i)))
  exact mul_le_of_le_one_left (by positivity) h

/-- **Jensen's inequality for the spectral measure of `D`** (second inequality of Eq. (16)).
`b` is an orthonormal eigenbasis of `D` with eigenvalues `Δ i ≥ 0`.  For a nonzero vector `φ`
with finite energy `∑ᵢ Δᵢ |⟨bᵢ|φ⟩|²` and `s ≥ 0`,
`‖φ‖² exp(-2 s ⟨D⟩_φ) ≤ ∑ᵢ e^{-2sΔᵢ} |⟨bᵢ|φ⟩|² = ‖e^{-sD} φ‖²`,
where `⟨D⟩_φ = (∑ᵢ Δᵢ |⟨bᵢ|φ⟩|²) / ‖φ‖²`.  With `r = e^{-s}` and `‖φ‖ = 1` this is the paper's
`‖r^D φ‖² ≥ r^{2⟨D⟩_φ}`.

(`[CompleteSpace H]` is not needed: a space with a Hilbert basis is automatically complete.) -/
theorem jensen_spectral (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ) (hΔ : ∀ i, 0 ≤ Δ i)
    (φ : H) (hφ : φ ≠ 0) (s : ℝ) (hs : 0 ≤ s)
    (hE : Summable (fun i => Δ i * ‖⟪b i, φ⟫_ℂ‖ ^ 2)) :
    ‖φ‖ ^ 2 * Real.exp (-(2 * s * ((∑' i, Δ i * ‖⟪b i, φ⟫_ℂ‖ ^ 2) / ‖φ‖ ^ 2)))
      ≤ ∑' i, Real.exp (-(2 * s * Δ i)) * ‖⟪b i, φ⟫_ℂ‖ ^ 2 :=
  jensen_exp_weighted (fun i => ‖⟪b i, φ⟫_ℂ‖ ^ 2) Δ (fun i => by positivity)
    (hasSum_norm_sq_inner_basis b φ) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ)) (2 * s) hE
    (summable_exp_neg_mul_norm_sq_inner b Δ hΔ φ s hs)

/-- Eq. (16) for a unit vector, in the paper's form `‖r^D φ‖² ≥ r^{2⟨D⟩_φ}` with `r = e^{-s}`:
`exp(-2 s ∑ᵢ Δᵢ |⟨bᵢ|φ⟩|²) ≤ ∑ᵢ e^{-2sΔᵢ} |⟨bᵢ|φ⟩|²`. -/
theorem jensen_spectral_of_norm_eq_one (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ)
    (hΔ : ∀ i, 0 ≤ Δ i) (φ : H) (hφ : ‖φ‖ = 1) (s : ℝ) (hs : 0 ≤ s)
    (hE : Summable (fun i => Δ i * ‖⟪b i, φ⟫_ℂ‖ ^ 2)) :
    Real.exp (-(2 * s * ∑' i, Δ i * ‖⟪b i, φ⟫_ℂ‖ ^ 2))
      ≤ ∑' i, Real.exp (-(2 * s * Δ i)) * ‖⟪b i, φ⟫_ℂ‖ ^ 2 := by
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    simp at hφ
  simpa [hφ] using jensen_spectral b Δ hΔ φ hφ0 s hs hE

/-- The final "`> 0`" of Eq. (16): for a nonzero finite-energy vector the spectral sum
`∑ᵢ e^{-2sΔᵢ} |⟨bᵢ|φ⟩|² = ‖e^{-sD} φ‖²` is strictly positive. -/
theorem tsum_exp_neg_mul_norm_sq_inner_pos (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ)
    (hΔ : ∀ i, 0 ≤ Δ i) (φ : H) (hφ : φ ≠ 0) (s : ℝ) (hs : 0 ≤ s)
    (hE : Summable (fun i => Δ i * ‖⟪b i, φ⟫_ℂ‖ ^ 2)) :
    0 < ∑' i, Real.exp (-(2 * s * Δ i)) * ‖⟪b i, φ⟫_ℂ‖ ^ 2 :=
  lt_of_lt_of_le (mul_pos (pow_pos (norm_pos_iff.mpr hφ) 2) (Real.exp_pos _))
    (jensen_spectral b Δ hΔ φ hφ s hs hE)

end Jensen

/-! ### The full chain of Eq. (16) -/

section Chain

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Eq. (16), full chain**, abstractly:
`a₀(u) ‖P‖_HS ≥ ‖r^D U† ψ_u‖² ≥ r^{2⟨D⟩_{U†ψ_u}} > 0`, and consequently `a₀(u) > 0`.

In addition to the hypotheses of `reflection_positivity_bound`, let `b` be an orthonormal
eigenbasis of `D` with eigenvalues `Δ i ≥ 0`, and let `φ ≠ 0` be a finite-energy vector with
`A† ψ = e^{-sD} φ`, expressed through the coefficients in the basis `b`
(in the paper `A = U r^D`, `r = e^{-s}`, so that `A† ψ = r^D U† ψ` and `φ = U† ψ`).  Then

* `⟨ψ|Ω⟩ > 0` ("reflection positivity gives `a₀(u) > 0`"), and
* `‖φ‖² exp(-2 s ⟨D⟩_φ) ≤ ⟨ψ|Ω⟩ · N · ‖ψ‖` with `⟨D⟩_φ = (∑ᵢ Δᵢ |⟨bᵢ|φ⟩|²)/‖φ‖²`.

For unit vectors `ψ`, `φ` the second statement is `r^{2⟨D⟩_φ} ≤ a₀ N`. -/
theorem reflection_positivity_jensen (Ω ψ : H) (hΩ : ‖Ω‖ = 1)
    (Θ : H →ₗᵢ⋆[ℂ] H) (hΘ : Θ Ω = Ω)
    (P : H →ₗ[ℂ] H →ₗ[ℂ] H) (N : ℝ)
    (hP : ∀ φ v w, ‖⟪φ, P v w⟫_ℂ‖ ≤ N * ‖φ‖ * ‖v‖ * ‖w‖)
    (A : H →L[ℂ] H) (hA : ∀ v, P Ω v = A v) (hAΩ : A Ω = Ω)
    (hrp : ∀ v, 0 ≤ (⟪ψ, P (Θ v) v⟫_ℂ).re ∧ (⟪ψ, P (Θ v) v⟫_ℂ).im = 0)
    (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ) (hΔ : ∀ i, 0 ≤ Δ i) (s : ℝ) (hs : 0 ≤ s)
    (φ : H) (hφ : φ ≠ 0)
    (hAφ : ∀ i, ⟪b i, ContinuousLinearMap.adjoint A ψ⟫_ℂ
      = (Real.exp (-(s * Δ i)) : ℂ) * ⟪b i, φ⟫_ℂ)
    (hE : Summable (fun i => Δ i * ‖⟪b i, φ⟫_ℂ‖ ^ 2)) :
    0 < (⟪ψ, Ω⟫_ℂ).re ∧
      ‖φ‖ ^ 2 * Real.exp (-(2 * s * ((∑' i, Δ i * ‖⟪b i, φ⟫_ℂ‖ ^ 2) / ‖φ‖ ^ 2)))
        ≤ (⟪ψ, Ω⟫_ℂ).re * N * ‖ψ‖ := by
  obtain ⟨-, hre, hbound⟩ := reflection_positivity_bound Ω ψ hΩ Θ hΘ P N hP A hA hAΩ hrp
  -- Parseval: `‖A† ψ‖² = ∑ᵢ e^{-2sΔᵢ} |⟨bᵢ|φ⟩|²`
  have hterm : ∀ i, ‖⟪b i, ContinuousLinearMap.adjoint A ψ⟫_ℂ‖ ^ 2
      = Real.exp (-(2 * s * Δ i)) * ‖⟪b i, φ⟫_ℂ‖ ^ 2 := by
    intro i
    rw [hAφ i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  have hpars := hasSum_norm_sq_inner_basis b (ContinuousLinearMap.adjoint A ψ)
  simp only [hterm] at hpars
  -- Jensen, then reflection positivity + Cauchy–Schwarz
  have hchain : ‖φ‖ ^ 2 * Real.exp (-(2 * s * ((∑' i, Δ i * ‖⟪b i, φ⟫_ℂ‖ ^ 2) / ‖φ‖ ^ 2)))
      ≤ (⟪ψ, Ω⟫_ℂ).re * N * ‖ψ‖ :=
    ((jensen_spectral b Δ hΔ φ hφ s hs hE).trans_eq hpars.tsum_eq).trans hbound
  refine ⟨?_, hchain⟩
  have hpos : 0 < (⟪ψ, Ω⟫_ℂ).re * N * ‖ψ‖ :=
    lt_of_lt_of_le (mul_pos (pow_pos (norm_pos_iff.mpr hφ) 2) (Real.exp_pos _)) hchain
  rcases hre.eq_or_lt with h0 | h
  · rw [← h0, zero_mul, zero_mul] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact h

end Chain

end ImpurityBound

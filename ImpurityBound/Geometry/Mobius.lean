import Mathlib

/-!
# Möbius geometry behind Eq. (S3) and the constants `C`, `a`, `d`  (module M10)

This file formalizes the geometric statements of Sec. S4, third paragraph (page 7), of
"Bulk Entanglement Bounds Quantum Impurity Entropy from Below", together with the disk
automorphism `m(z) = (z + z₀)/(1 + z̄₀ z)` introduced in Sec. S3 (the paragraph before Eq. (S2)).
Everything is generic in the parameters; the numerical values `C = 11 + 6√3` etc. are the
business of `ImpurityBound.Geometry.Constants`.

## (a) Disk automorphisms and Eq. (S3)

Paper: *"The inner disk now has center of modulus `qd` and radius `qa` [...].  Writing it as the
image of a disk of radius `e^{-ℓ}` under a disk automorphism gives
`cosh ℓ = (1 - q²d² + q²a²)/(2qa)`, `λ sinh ℓ = (1 + q²d² - q²a²)/(2qa)`"* (Eq. (S3)), with
`λ = (1 + |z₀|²)/(1 - |z₀|²)` as in Eq. (S2).

* `diskAut z₀ z = (z + z₀)/(1 + conj z₀ * z)`; it fixes the unit disk (`norm_diskAut_lt_one`) and
  has inverse `diskAut (-z₀)` (`diskAut_neg_diskAut`).
* `diskAut_image_disk`: the image of the centred disk of radius `ρ` is the round disk of centre
  `z₀ (1 - ρ²)/(1 - |z₀|²ρ²)` and radius `ρ (1 - |z₀|²)/(1 - |z₀|²ρ²)`.
* `exists_diskAut_params`: for an inner disk of centre modulus `Dc ≥ 0` and radius `A > 0` with
  `Dc + A < 1` there are `k ∈ [0,1)`, `ℓ > 0` realising it, and they satisfy Eq. (S3).
* `exists_diskAut_image`, `diskAut_image_of_cosh`: the same statement phrased directly for the
  disk `{|w - Dc| < A}`; in the second form `ℓ` and `λ` are *any* numbers satisfying Eq. (S3)
  (this is the form in which the constants `ellStar`, `lamStar` of M09 enter).
* `lam_sq_of_cosh_sinh`: "subtracting the squares of the two expressions gives
  `λ² = 1 + (C+1)/(2 sinh² ℓ)`", in the generic form `λ² = 1 + (Dc/A)²/sinh² ℓ`.

## (b) Inversive distance

Paper: *"Every pair of circles has the same inversive distance `C`, which can be evaluated in
either set of coordinates, `C = 3/(2s_*²) - 1 = (2d² - a²)/a² = (1 - d² + a²)/(2a)`."*

* `inversiveDist c₁ r₁ c₂ r₂ = (|c₁ - c₂|² - r₁² - r₂²)/(2 r₁ r₂)`.  Radii are *signed*: a
  negative radius stands for the exterior of the circle (`orientedDisk`).  This is the
  sign/orientation convention needed for the third evaluation: the outer unit circle bounds the
  image of the first disk from the *outside*, so it enters with radius `-1`.
* Evaluations: `inversiveDist_one_omega` (and its two companions) `= 3/(2s²) - 1`;
  `inversiveDist_opposite` `= (2|p|² - a²)/a²`; `inversiveDist_unit_exterior`
  `= (1 - |p|² + a²)/(2a)`.
* Invariance under Möbius transformations: `inversiveDist_eq_of_congr` (Hermitian `2 × 2`
  matrices `circleMatrix c r = !![1, -c; -conj c, |c|² - r²]` and congruence `Mᴴ H M`), and the
  point-set version `inversiveDist_mobius`: if `z ↦ (M₀₀ z + M₀₁)/(M₁₀ z + M₁₁)` maps two
  oriented disks to two oriented disks, the inversive distances agree.

## (c) Normal form of the three-disk configuration

Paper: *"Use the reflection-invariant circle as the outer unit circle and place the origin at the
hyperbolic midpoint of the two inner disk centers.  Their Euclidean centers are then opposite, at
distance `d` from zero, and their radii are equal to `a`. [...]  Thus [...]
`a = [C + √((C+1)(C-1/2))]⁻¹`, and `d = a √((C+1)/2)`."*

For `0 < s < √3/2`, `C = threeDiskC s = 3/(2s²) - 1`, `a = innerRadius C`, `d = innerDist C`,
`κ = √(1 - s²)`, `μ = (1 + s - κ)/(1 + s + κ)` and the explicit Möbius transformation
`normalMap s z = i μ (z + κ)/(z - κ)`:

* `three_disks_normal_form`: `M` maps the circle `|z - 1| = s` onto the unit circle and the disk
  `|z - 1| < s` to `{|w| > 1}`; it maps the disks `|z - ω| < s`, `|z - ω²| < s`
  (`ω = exp(2πi/3)`) onto the disks `|w ∓ d| < a`; it intertwines `z ↦ conj z` with the
  reflection `w ↦ -conj w` through the imaginary diameter, which exchanges the two inner disks;
  and `0 < a < d`, `d + a < 1`.  This is proved by explicit computation.
* `inversive_inner_param`, `inversive_outer_param`, `three_disks_inversive_chain`:
  `(2d² - a²)/a² = C = (1 - d² + a²)/(2a)`, each term being an `inversiveDist`.
* `inversive_params_unique`, `normal_form_params_forced`: the paper's route.  For *any* Möbius
  transformation bringing the three disks to a normal form (outer unit circle, two disks of
  radius `a'` centred at `±p`), invariance of the inversive distance forces
  `a' = innerRadius C` and `|p| = innerDist C`.  `normalMatrix_normal_form` shows that the
  explicit `normalMap s` (the Möbius transformation of the invertible matrix `normalMatrix s`)
  satisfies the hypotheses, so the two routes agree.  `exists_three_disks_normal_form` is the
  existential packaging ("there is a Möbius transformation `M` and a point `p`, `|p| = d`").

## Remarks on faithfulness

* No statement of the paper had to be weakened.
* Orientation: the paper's `C = (1 - d² + a²)/(2a)` is the inversive distance of an inner circle
  and the outer unit circle *oriented as the boundary of the image of the first disk*, i.e. of
  `{|w| > 1}`; in the formula this is the signed radius `-1` (with radius `+1` one gets `-C`).
* Pole: `normalMap s` is not defined at `z = κ`, which lies in the first disk.  The equivalences
  in `three_disks_normal_form` are stated for `z ≠ κ`; `three_disks_normal_form_inner` records
  that the two inner-disk equivalences also hold at `z = κ` with Lean's convention `x / 0 = 0`
  (both sides are false there).
* "Hyperbolic midpoint": the paper's normalisation is used in the form of its consequence, that
  the Euclidean centres of the two inner disks are opposite (`±d`) with equal radii; the
  rotation `w ↦ -w` about the origin, a disk automorphism, exchanges the two inner disks.
-/

open Complex ComplexConjugate Matrix Filter Topology

namespace ImpurityBound.Geometry

/-! ### Auxiliary lemmas -/

private theorem norm_lt_iff_normSq_lt {u : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖u‖ < R ↔ Complex.normSq u < R ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact (sq_lt_sq₀ (norm_nonneg u) hR.le).symm

private theorem norm_eq_iff_normSq_eq {u : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖u‖ = R ↔ Complex.normSq u = R ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg u) hR.le).symm

private theorem lt_norm_iff_lt_normSq {u : ℂ} {R : ℝ} (hR : 0 < R) :
    R < ‖u‖ ↔ R ^ 2 < Complex.normSq u := by
  rw [Complex.normSq_eq_norm_sq]
  exact (sq_lt_sq₀ hR.le (norm_nonneg u)).symm

private theorem sign_transfer {X A Y B k : ℝ} (hk : 0 < k) (h : X - A = k * (Y - B)) :
    (X < A ↔ Y < B) ∧ (X = A ↔ Y = B) ∧ (A < X ↔ B < Y) := by
  refine ⟨⟨fun hx => ?_, fun hy => ?_⟩, ⟨fun hx => ?_, fun hy => ?_⟩, ⟨fun hx => ?_, fun hy => ?_⟩⟩
  · by_contra hy
    rw [not_lt] at hy
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hy)]
  · nlinarith [mul_pos hk (sub_pos.mpr hy)]
  · have h0 : k * (Y - B) = 0 := by rw [← h, hx, sub_self]
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact absurd h0 hk.ne'
    · linarith
  · rw [hy, sub_self, mul_zero] at h
    linarith
  · by_contra hy
    rw [not_lt] at hy
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hy)]
  · nlinarith [mul_pos hk (sub_pos.mpr hy)]

private theorem div_neg_iff_mul_neg {a b : ℝ} (hb : b ≠ 0) : a / b < 0 ↔ a * b < 0 := by
  have hb2 : 0 < b ^ 2 := by positivity
  have : a / b = a * b / b ^ 2 := by field_simp
  rw [this, div_lt_iff₀ hb2, zero_mul]

private theorem pos_mul_div_neg_iff {k x b : ℝ} (hk : 0 < k) : k * x / b < 0 ↔ x / b < 0 := by
  rw [mul_div_assoc]
  constructor
  · intro h
    by_contra hcon
    rw [not_lt] at hcon
    exact absurd h (not_lt.mpr (mul_nonneg hk.le hcon))
  · intro h
    exact mul_neg_of_pos_of_neg hk h

/-- A continuous real function that is negative just to the left of `0` and nonnegative just to
the right of `0` (off an exceptional set with at most one element) vanishes at `0`. -/
private theorem eq_zero_of_sign_change {F : ℝ → ℝ} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε)
    {S : Set ℝ} (hS : S.Subsingleton)
    (hneg : ∀ ξ, -ε < ξ → ξ < 0 → ξ ∉ S → F ξ < 0)
    (hpos : ∀ ξ, 0 < ξ → ξ < ε → ξ ∉ S → 0 ≤ F ξ) : F 0 = 0 := by
  have hSev : ∀ᶠ ξ in 𝓝[≠] (0 : ℝ), ξ ∉ S := by
    have hcl : IsClosed (S \ {0}) := (hS.finite.subset Set.sdiff_subset).isClosed
    have hmem : (S \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := hcl.compl_mem_nhds (by simp)
    have h1 : ∀ᶠ ξ in 𝓝[≠] (0 : ℝ), ξ ∈ (S \ {0})ᶜ := nhdsWithin_le_nhds hmem
    have h2 : ∀ᶠ ξ in 𝓝[≠] (0 : ℝ), ξ ∈ ({0}ᶜ : Set ℝ) := self_mem_nhdsWithin
    filter_upwards [h1, h2] with ξ hξ1 hξ2 hξS
    exact hξ1 ⟨hξS, hξ2⟩
  have htl : Tendsto F (𝓝[<] (0 : ℝ)) (𝓝 (F 0)) :=
    (hF.tendsto 0).mono_left nhdsWithin_le_nhds
  have htr : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    (hF.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : F 0 ≤ 0 := by
    apply le_of_tendsto htl
    have e1 : ∀ᶠ ξ in 𝓝[<] (0 : ℝ), ξ < 0 := self_mem_nhdsWithin
    have e2 : ∀ᶠ ξ in 𝓝[<] (0 : ℝ), -ε < ξ :=
      nhdsWithin_le_nhds (eventually_gt_nhds (by linarith))
    have hsub : Set.Iio (0 : ℝ) ⊆ {0}ᶜ := fun x hx => ne_of_lt hx
    have e3 : ∀ᶠ ξ in 𝓝[<] (0 : ℝ), ξ ∉ S := hSev.filter_mono (nhdsWithin_mono 0 hsub)
    filter_upwards [e1, e2, e3] with ξ h1 h2 h3
    exact (hneg ξ h2 h1 h3).le
  have hge : 0 ≤ F 0 := by
    apply ge_of_tendsto htr
    have e1 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 < ξ := self_mem_nhdsWithin
    have e2 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ < ε :=
      nhdsWithin_le_nhds (eventually_lt_nhds hε)
    have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun x hx => ne_of_gt hx
    have e3 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ ∉ S := hSev.filter_mono (nhdsWithin_mono 0 hsub)
    filter_upwards [e1, e2, e3] with ξ h1 h2 h3
    exact hpos ξ h1 h2 h3
  exact le_antisymm hle hge

/-! ### (a) Disk automorphisms and Eq. (S3) -/

/-- The disk automorphism `m(z) = (z + z₀)/(1 + z̄₀ z)` of Sec. S3 (before Eq. (S2)). -/
noncomputable def diskAut (z₀ z : ℂ) : ℂ := (z + z₀) / (1 + conj z₀ * z)

private theorem diskAut_key_real (a b x y ρ N : ℝ) (hN : N ≠ 0)
    (hNdef : N = 1 - (a ^ 2 + b ^ 2) * ρ ^ 2) :
    (x - a) ^ 2 + (y - b) ^ 2 - ρ ^ 2 * ((1 - (a * x + b * y)) ^ 2 + (a * y - b * x) ^ 2) =
      N * ((x - a * ((1 - ρ ^ 2) / N)) ^ 2 + (y - b * ((1 - ρ ^ 2) / N)) ^ 2 -
        (ρ * (1 - (a ^ 2 + b ^ 2)) / N) ^ 2) := by
  field_simp
  subst hNdef
  ring

/-- Algebraic identity behind `diskAut_image_disk`:
`|w - z₀|² - ρ²|1 - z̄₀ w|² = N (|w - z₀ c|² - R²)` with `N = 1 - |z₀|²ρ²`,
`c = (1 - ρ²)/N`, `R = ρ(1 - |z₀|²)/N`. -/
theorem diskAut_key (z₀ w : ℂ) (ρ : ℝ) (hN : 1 - ‖z₀‖ ^ 2 * ρ ^ 2 ≠ 0) :
    Complex.normSq (w - z₀) - ρ ^ 2 * Complex.normSq (1 - conj z₀ * w) =
      (1 - ‖z₀‖ ^ 2 * ρ ^ 2) *
        (Complex.normSq (w - z₀ * ((1 - ρ ^ 2) / (1 - ‖z₀‖ ^ 2 * ρ ^ 2) : ℝ)) -
          (ρ * (1 - ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2 * ρ ^ 2)) ^ 2) := by
  have hk : ‖z₀‖ ^ 2 = z₀.re ^ 2 + z₀.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hk] at hN ⊢
  have h := diskAut_key_real z₀.re z₀.im w.re w.im ρ _ hN rfl
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination h

/-- `m(z) - z₀ = z (1 - |z₀|²)/(1 + z̄₀ z)`. -/
theorem diskAut_sub (z₀ z : ℂ) (h : 1 + conj z₀ * z ≠ 0) :
    diskAut z₀ z - z₀ = z * (1 - Complex.normSq z₀) / (1 + conj z₀ * z) := by
  unfold diskAut
  rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h, ← Complex.mul_conj z₀]
  ring

/-- `1 - z̄₀ m(z) = (1 - |z₀|²)/(1 + z̄₀ z)`. -/
theorem one_sub_conj_mul_diskAut (z₀ z : ℂ) (h : 1 + conj z₀ * z ≠ 0) :
    1 - conj z₀ * diskAut z₀ z = (1 - Complex.normSq z₀) / (1 + conj z₀ * z) := by
  unfold diskAut
  rw [eq_div_iff h, sub_mul, mul_assoc, div_mul_cancel₀ _ h, ← Complex.mul_conj z₀]
  ring

private theorem one_add_conj_mul_ne_zero {z₀ z : ℂ} (hz₀ : ‖z₀‖ < 1) (hz : ‖z‖ < 1) :
    1 + conj z₀ * z ≠ 0 := by
  intro h
  have h1 : conj z₀ * z = -1 := by linear_combination h
  have h2 : ‖conj z₀ * z‖ = 1 := by rw [h1]; simp
  rw [norm_mul, Complex.norm_conj] at h2
  have : ‖z₀‖ * ‖z‖ < 1 := by
    nlinarith [norm_nonneg z₀, norm_nonneg z]
  linarith

/-- The image of the centred disk of radius `ρ` under the disk automorphism `diskAut z₀` is the
round disk of centre `z₀ (1 - ρ²)/(1 - |z₀|²ρ²)` and radius `ρ (1 - |z₀|²)/(1 - |z₀|²ρ²)`. -/
theorem diskAut_image_disk {z₀ : ℂ} (hz : ‖z₀‖ < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (w : ℂ) :
    (∃ z, ‖z‖ < ρ ∧ diskAut z₀ z = w) ↔
      ‖w - z₀ * ((1 - ρ ^ 2) / (1 - ‖z₀‖ ^ 2 * ρ ^ 2) : ℝ)‖ <
        ρ * (1 - ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2 * ρ ^ 2) := by
  have hk0 : 0 ≤ ‖z₀‖ := norm_nonneg z₀
  have hk2 : ‖z₀‖ ^ 2 < 1 := by nlinarith
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hN : 0 < 1 - ‖z₀‖ ^ 2 * ρ ^ 2 := by nlinarith [sq_nonneg ‖z₀‖, sq_nonneg ρ]
  have hR : 0 < ρ * (1 - ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2 * ρ ^ 2) :=
    div_pos (mul_pos hρ0 (by linarith)) hN
  have hkey := diskAut_key z₀ w ρ hN.ne'
  rw [norm_lt_iff_normSq_lt hR]
  have hns : Complex.normSq z₀ = ‖z₀‖ ^ 2 := Complex.normSq_eq_norm_sq z₀
  have h1k : (1 : ℂ) - Complex.normSq z₀ ≠ 0 := by
    rw [hns]
    have : (1 : ℝ) - ‖z₀‖ ^ 2 ≠ 0 := by linarith
    exact_mod_cast this
  constructor
  · rintro ⟨z, hzρ, rfl⟩
    have hz1 : ‖z‖ < 1 := hzρ.trans hρ1
    have hd : 1 + conj z₀ * z ≠ 0 := one_add_conj_mul_ne_zero hz hz1
    have hdn : 0 < Complex.normSq (1 + conj z₀ * z) := Complex.normSq_pos.mpr hd
    rw [diskAut_sub z₀ z hd, one_sub_conj_mul_diskAut z₀ z hd] at hkey
    have hzρ2 : Complex.normSq z < ρ ^ 2 := (norm_lt_iff_normSq_lt hρ0).mp hzρ
    have e1 : Complex.normSq ((1 : ℂ) - Complex.normSq z₀) = (1 - ‖z₀‖ ^ 2) ^ 2 := by
      have : ((1 : ℂ) - (Complex.normSq z₀ : ℂ)) = ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [hns]; push_cast; ring
      rw [this, Complex.normSq_ofReal]; ring
    rw [map_div₀, map_div₀, map_mul, e1] at hkey
    have hneg : Complex.normSq z * (1 - ‖z₀‖ ^ 2) ^ 2 / Complex.normSq (1 + conj z₀ * z) -
        ρ ^ 2 * ((1 - ‖z₀‖ ^ 2) ^ 2 / Complex.normSq (1 + conj z₀ * z)) < 0 := by
      have : Complex.normSq z * (1 - ‖z₀‖ ^ 2) ^ 2 / Complex.normSq (1 + conj z₀ * z) -
        ρ ^ 2 * ((1 - ‖z₀‖ ^ 2) ^ 2 / Complex.normSq (1 + conj z₀ * z)) =
          (Complex.normSq z - ρ ^ 2) * ((1 - ‖z₀‖ ^ 2) ^ 2 / Complex.normSq (1 + conj z₀ * z)) := by
        ring
      rw [this]
      exact mul_neg_of_neg_of_pos (by linarith) (div_pos (by nlinarith) hdn)
    rw [hkey] at hneg
    by_contra hcon
    exact absurd hneg (not_lt.mpr (mul_nonneg hN.le (by linarith)))
  · intro hw
    have hneg : Complex.normSq (w - z₀) - ρ ^ 2 * Complex.normSq (1 - conj z₀ * w) < 0 := by
      rw [hkey]; exact mul_neg_of_pos_of_neg hN (by linarith)
    have hd : 1 - conj z₀ * w ≠ 0 := by
      intro h0
      rw [h0, map_zero, mul_zero, sub_zero] at hneg
      exact absurd hneg (not_lt.mpr (Complex.normSq_nonneg _))
    have hdn : 0 < Complex.normSq (1 - conj z₀ * w) := Complex.normSq_pos.mpr hd
    refine ⟨(w - z₀) / (1 - conj z₀ * w), ?_, ?_⟩
    · rw [norm_lt_iff_normSq_lt hρ0, map_div₀, div_lt_iff₀ hdn]
      linarith
    · unfold diskAut
      have e2 : (w - z₀) / (1 - conj z₀ * w) + z₀ =
          w * (1 - Complex.normSq z₀) / (1 - conj z₀ * w) := by
        rw [eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd, ← Complex.mul_conj z₀]; ring
      have e3 : 1 + conj z₀ * ((w - z₀) / (1 - conj z₀ * w)) =
          (1 - Complex.normSq z₀) / (1 - conj z₀ * w) := by
        rw [eq_div_iff hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd, ← Complex.mul_conj z₀]; ring
      rw [e2, e3, div_div_div_cancel_right₀ hd, mul_div_assoc, div_self h1k, mul_one]

/-- `m(0) = z₀`. -/
theorem diskAut_zero (z₀ : ℂ) : diskAut z₀ 0 = z₀ := by
  simp [diskAut]

/-- `diskAut z₀` maps the open unit disk into itself. -/
theorem norm_diskAut_lt_one {z₀ z : ℂ} (hz₀ : ‖z₀‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskAut z₀ z‖ < 1 := by
  have hd := one_add_conj_mul_ne_zero hz₀ hz
  have hdn : 0 < Complex.normSq (1 + conj z₀ * z) := Complex.normSq_pos.mpr hd
  have h1 : Complex.normSq z₀ < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z₀]
  have h2 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have key : Complex.normSq (1 + conj z₀ * z) - Complex.normSq (z + z₀) =
      (1 - Complex.normSq z₀) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [norm_lt_iff_normSq_lt one_pos, one_pow]
  unfold diskAut
  rw [map_div₀, div_lt_one hdn]
  nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

/-- `diskAut (-z₀)` is the inverse of `diskAut z₀` on the unit disk. -/
theorem diskAut_neg_diskAut {z₀ z : ℂ} (hz₀ : ‖z₀‖ < 1) (hz : ‖z‖ < 1) :
    diskAut (-z₀) (diskAut z₀ z) = z := by
  have hd := one_add_conj_mul_ne_zero hz₀ hz
  have h1k : (1 : ℂ) - Complex.normSq z₀ ≠ 0 := by
    have : (1 : ℝ) - ‖z₀‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z₀]
    rw [Complex.normSq_eq_norm_sq]
    exact_mod_cast this
  have e : diskAut (-z₀) (diskAut z₀ z) =
      (diskAut z₀ z - z₀) / (1 - conj z₀ * diskAut z₀ z) := by
    rw [diskAut, map_neg]
    congr 1
    ring
  rw [e, diskAut_sub z₀ z hd, one_sub_conj_mul_diskAut z₀ z hd, div_div_div_cancel_right₀ hd,
    mul_div_assoc, div_self h1k, mul_one]

/-- **Eq. (S3).**  An inner disk of centre modulus `Dc` and radius `A` (`Dc + A < 1`) is the image
of the centred disk of radius `e^{-ℓ}` under a disk automorphism with parameter `|z₀| = k`
(the first two equations say that the centre and the radius given by `diskAut_image_disk` are
`Dc` and `A`), where `cosh ℓ = (1 - Dc² + A²)/(2A)` and `λ sinh ℓ = (1 + Dc² - A²)/(2A)`,
`λ = (1 + k²)/(1 - k²)` being the factor of Eq. (S2).  In the paper `Dc = q d`, `A = q a`. -/
theorem exists_diskAut_params {A Dc : ℝ} (hA : 0 < A) (hD : 0 ≤ Dc) (h : Dc + A < 1) :
    ∃ k ℓ : ℝ, 0 ≤ k ∧ k < 1 ∧ 0 < ℓ ∧
      k * (1 - Real.exp (-ℓ) ^ 2) / (1 - k ^ 2 * Real.exp (-ℓ) ^ 2) = Dc ∧
      Real.exp (-ℓ) * (1 - k ^ 2) / (1 - k ^ 2 * Real.exp (-ℓ) ^ 2) = A ∧
      Real.cosh ℓ = (1 - Dc ^ 2 + A ^ 2) / (2 * A) ∧
      (1 + k ^ 2) / (1 - k ^ 2) * Real.sinh ℓ = (1 + Dc ^ 2 - A ^ 2) / (2 * A) := by
  -- the discriminant
  have hΔ : 0 < (1 - Dc - A) * (1 - Dc + A) * (1 + Dc - A) * (1 + Dc + A) := by
    have h1 : 0 < 1 - Dc - A := by linarith
    have h2 : 0 < 1 - Dc + A := by linarith
    have h3 : 0 < 1 + Dc - A := by linarith
    have h4 : 0 < 1 + Dc + A := by linarith
    positivity
  obtain ⟨E, hE, hE2⟩ : ∃ E : ℝ, 0 < E ∧
      E ^ 2 = (1 - Dc - A) * (1 - Dc + A) * (1 + Dc - A) * (1 + Dc + A) :=
    ⟨√((1 - Dc - A) * (1 - Dc + A) * (1 + Dc - A) * (1 + Dc + A)), Real.sqrt_pos.mpr hΔ,
      Real.sq_sqrt hΔ.le⟩
  set S : ℝ := 1 + Dc ^ 2 - A ^ 2 with hS
  set T : ℝ := 1 - Dc ^ 2 + A ^ 2 with hT
  have hES : E ^ 2 = S ^ 2 - 4 * Dc ^ 2 := by rw [hE2, hS]; ring
  have hET : E ^ 2 = T ^ 2 - 4 * A ^ 2 := by rw [hE2, hT]; ring
  have hST : S + T = 2 := by rw [hS, hT]; ring
  have hS2 : 0 < S - 2 * Dc := by
    have : S - 2 * Dc = (1 - Dc - A) * (1 - Dc + A) := by rw [hS]; ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have hT2 : 0 < T - 2 * A := by
    have : T - 2 * A = (1 - Dc - A) * (1 + Dc - A) := by rw [hT]; ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have hP : 0 < S + E := by linarith
  have hQ : 0 < T + E := by linarith
  set k : ℝ := 2 * Dc / (S + E) with hk
  set ρ : ℝ := 2 * A / (T + E) with hρ
  have hkP : k * (S + E) = 2 * Dc := by rw [hk]; field_simp
  have hρQ : ρ * (T + E) = 2 * A := by rw [hρ]; field_simp
  have hk0 : 0 ≤ k := div_nonneg (by linarith) hP.le
  have hk1 : k < 1 := by rw [hk, div_lt_one hP]; linarith
  have hρ0 : 0 < ρ := div_pos (by linarith) hQ
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hQ]; linarith
  have hk2 : k ^ 2 * (S + E) = S - E := by
    apply mul_right_cancel₀ hP.ne'
    linear_combination (k * (S + E) + 2 * Dc) * hkP + hES
  have hρ2 : ρ ^ 2 * (T + E) = T - E := by
    apply mul_right_cancel₀ hQ.ne'
    linear_combination (ρ * (T + E) + 2 * A) * hρQ + hET
  have h1k : (1 - k ^ 2) * (S + E) = 2 * E := by linear_combination -hk2
  have h1ρ : (1 - ρ ^ 2) * (T + E) = 2 * E := by linear_combination -hρ2
  have h1kp : (1 + k ^ 2) * (S + E) = 2 * S := by linear_combination hk2
  have h1ρp : (1 + ρ ^ 2) * (T + E) = 2 * T := by linear_combination hρ2
  have hden : (1 - k ^ 2 * ρ ^ 2) * ((S + E) * (T + E)) = 4 * E := by
    linear_combination (-(ρ ^ 2 * (T + E))) * hk2 - (S - E) * hρ2 + 2 * E * hST
  have hPQ : (S + E) * (T + E) ≠ 0 := (mul_pos hP hQ).ne'
  have hden0 : 1 - k ^ 2 * ρ ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hden
    linarith
  have h1k0 : 1 - k ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1k
    linarith
  have hexp : Real.exp (-(-Real.log ρ)) = ρ := by rw [neg_neg, Real.exp_log hρ0]
  have hexp' : Real.exp (-Real.log ρ) = ρ⁻¹ := by rw [Real.exp_neg, Real.exp_log hρ0]
  refine ⟨k, -Real.log ρ, hk0, hk1, ?_, ?_, ?_, ?_, ?_⟩
  · have := Real.log_neg hρ0 hρ1
    linarith
  · rw [hexp, div_eq_iff hden0]
    apply mul_right_cancel₀ hPQ
    linear_combination ((1 - ρ ^ 2) * (T + E)) * hkP + 2 * Dc * h1ρ - Dc * hden
  · rw [hexp, div_eq_iff hden0]
    apply mul_right_cancel₀ hPQ
    linear_combination ((1 - k ^ 2) * (S + E)) * hρQ + 2 * A * h1k - A * hden
  · rw [Real.cosh_eq, hexp, hexp', div_eq_div_iff two_ne_zero (by positivity)]
    apply mul_right_cancel₀ (mul_pos hρ0 hQ).ne'
    have hinv : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ0.ne'
    linear_combination (2 * A * (T + E)) * hinv + 2 * A * h1ρp - 2 * T * hρQ
  · rw [Real.sinh_eq, hexp, hexp']
    have e1 : (1 + k ^ 2) / (1 - k ^ 2) = S / E := by
      rw [div_eq_div_iff h1k0 hE.ne']
      apply mul_right_cancel₀ hP.ne'
      linear_combination E * h1kp - S * h1k
    have e2 : (ρ⁻¹ - ρ) / 2 = E / (2 * A) := by
      rw [div_eq_div_iff two_ne_zero (by positivity)]
      apply mul_right_cancel₀ (mul_pos hρ0 hQ).ne'
      have hinv : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ0.ne'
      linear_combination (2 * A * (T + E)) * hinv + 2 * A * h1ρ - 2 * E * hρQ
    rw [e1, e2]
    field_simp

/-- Eq. (S3), set form: the disk of centre `Dc ≥ 0` and radius `A > 0` inside the unit disk is
*exactly* the image of the centred disk of radius `e^{-ℓ}` under the disk automorphism with real
parameter `z₀ = k`, where `cosh ℓ = (1 - Dc² + A²)/(2A)` and
`λ sinh ℓ = (1 + Dc² - A²)/(2A)`, `λ = (1 + k²)/(1 - k²)`. -/
theorem exists_diskAut_image {A Dc : ℝ} (hA : 0 < A) (hD : 0 ≤ Dc) (h : Dc + A < 1) :
    ∃ k ℓ : ℝ, 0 ≤ k ∧ k < 1 ∧ 0 < ℓ ∧
      (∀ w : ℂ, (∃ z, ‖z‖ < Real.exp (-ℓ) ∧ diskAut (k : ℂ) z = w) ↔ ‖w - (Dc : ℂ)‖ < A) ∧
      Real.cosh ℓ = (1 - Dc ^ 2 + A ^ 2) / (2 * A) ∧
      (1 + k ^ 2) / (1 - k ^ 2) * Real.sinh ℓ = (1 + Dc ^ 2 - A ^ 2) / (2 * A) := by
  obtain ⟨k, ℓ, hk0, hk1, hℓ, hDc, hAeq, hc, hs⟩ := exists_diskAut_params hA hD h
  refine ⟨k, ℓ, hk0, hk1, hℓ, ?_, hc, hs⟩
  intro w
  have hρ0 : 0 < Real.exp (-ℓ) := Real.exp_pos _
  have hρ1 : Real.exp (-ℓ) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hnorm : ‖(k : ℂ)‖ = k := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0]
  have himg := diskAut_image_disk (z₀ := (k : ℂ)) (by rw [hnorm]; exact hk1) hρ0 hρ1 w
  rw [hnorm, hAeq] at himg
  have hcen : (k : ℂ) *
      (((1 - Real.exp (-ℓ) ^ 2) / (1 - k ^ 2 * Real.exp (-ℓ) ^ 2) : ℝ) : ℂ) = (Dc : ℂ) := by
    rw [← Complex.ofReal_mul, ← hDc, mul_div_assoc]
  rw [hcen] at himg
  exact himg

/-- Eq. (S3), in the form used with explicit constants: if `ℓ > 0` and `lam` are *any* numbers
with `cosh ℓ = (1 - Dc² + A²)/(2A)` and `lam · sinh ℓ = (1 + Dc² - A²)/(2A)`, then the disk
`{|w - Dc| < A}` is the image of the centred disk of radius `e^{-ℓ}` under a disk automorphism
`diskAut k` whose parameter satisfies `lam = (1 + k²)/(1 - k²)` (the factor `λ` of Eq. (S2)). -/
theorem diskAut_image_of_cosh {A Dc : ℝ} (hA : 0 < A) (hD : 0 ≤ Dc) (h : Dc + A < 1)
    {ℓ lam : ℝ} (hℓ : 0 < ℓ) (hcosh : Real.cosh ℓ = (1 - Dc ^ 2 + A ^ 2) / (2 * A))
    (hlam : lam * Real.sinh ℓ = (1 + Dc ^ 2 - A ^ 2) / (2 * A)) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ lam = (1 + k ^ 2) / (1 - k ^ 2) ∧
      ∀ w : ℂ, (∃ z, ‖z‖ < Real.exp (-ℓ) ∧ diskAut (k : ℂ) z = w) ↔ ‖w - (Dc : ℂ)‖ < A := by
  obtain ⟨k, ℓ₀, hk0, hk1, hℓ₀, himg, hc, hs⟩ := exists_diskAut_image hA hD h
  have hℓeq : ℓ₀ = ℓ := by
    have h1 : Real.cosh ℓ₀ = Real.cosh ℓ := by rw [hc, hcosh]
    have h2 : |ℓ₀| ≤ |ℓ| := Real.cosh_le_cosh.mp h1.le
    have h3 : |ℓ| ≤ |ℓ₀| := Real.cosh_le_cosh.mp h1.ge
    rw [abs_of_pos hℓ, abs_of_pos hℓ₀] at h2 h3
    exact le_antisymm h2 h3
  subst hℓeq
  refine ⟨k, hk0, hk1, ?_, himg⟩
  have hsinh : Real.sinh ℓ₀ ≠ 0 := (Real.sinh_pos_iff.mpr hℓ).ne'
  exact mul_right_cancel₀ hsinh (hlam.trans hs.symm)

/-- "Subtracting the squares of the two expressions [of Eq. (S3)] gives
`λ² = 1 + (C+1)/(2 sinh² ℓ)`": in generic parameters, `λ² = 1 + (Dc/A)²/sinh² ℓ`
(and `(Dc/A)² = d²/a² = (C+1)/2` for `Dc = q d`, `A = q a`, see `innerDist_sq`). -/
theorem lam_sq_of_cosh_sinh {A Dc ℓ lam : ℝ} (hA : A ≠ 0) (hℓ : Real.sinh ℓ ≠ 0)
    (hcosh : Real.cosh ℓ = (1 - Dc ^ 2 + A ^ 2) / (2 * A))
    (hlam : lam * Real.sinh ℓ = (1 + Dc ^ 2 - A ^ 2) / (2 * A)) :
    lam ^ 2 = 1 + (Dc / A) ^ 2 / Real.sinh ℓ ^ 2 := by
  have h1 : Real.cosh ℓ ^ 2 = Real.sinh ℓ ^ 2 + 1 := Real.cosh_sq ℓ
  have h2 : (lam * Real.sinh ℓ) ^ 2 - Real.cosh ℓ ^ 2 = (Dc / A) ^ 2 - 1 := by
    rw [hcosh, hlam]
    field_simp
    ring
  have hs2 : Real.sinh ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hℓ
  have h3 : lam ^ 2 - 1 = (Dc / A) ^ 2 / Real.sinh ℓ ^ 2 := by
    rw [eq_div_iff hs2]
    linear_combination h2 + h1
  linarith

/-! ### (b) Inversive distance and its Möbius invariance -/

/-- The inversive distance `(|c₁ - c₂|² - r₁² - r₂²)/(2 r₁ r₂)` of the circles `|z - c₁| = |r₁|`
and `|z - c₂| = |r₂|`.  The radii are signed: `r > 0` orients the circle as the boundary of the
disk `|z - c| < r`, `r < 0` as the boundary of the exterior `|z - c| > -r` (see `orientedDisk`).
With this convention the inversive distance is invariant under Möbius transformations
(`inversiveDist_mobius`). -/
noncomputable def inversiveDist (c₁ : ℂ) (r₁ : ℝ) (c₂ : ℂ) (r₂ : ℝ) : ℝ :=
  (‖c₁ - c₂‖ ^ 2 - r₁ ^ 2 - r₂ ^ 2) / (2 * r₁ * r₂)

/-- The inversive distance is symmetric. -/
theorem inversiveDist_comm (c₁ : ℂ) (r₁ : ℝ) (c₂ : ℂ) (r₂ : ℝ) :
    inversiveDist c₁ r₁ c₂ r₂ = inversiveDist c₂ r₂ c₁ r₁ := by
  unfold inversiveDist
  rw [norm_sub_rev]
  ring

/-- Reversing the orientation of the first circle flips the sign of the inversive distance. -/
theorem inversiveDist_neg_left (c₁ : ℂ) (r₁ : ℝ) (c₂ : ℂ) (r₂ : ℝ) :
    inversiveDist c₁ (-r₁) c₂ r₂ = -inversiveDist c₁ r₁ c₂ r₂ := by
  unfold inversiveDist
  rw [neg_sq, mul_neg, neg_mul, div_neg]

/-- Reversing the orientation of the second circle flips the sign of the inversive distance. -/
theorem inversiveDist_neg_right (c₁ : ℂ) (r₁ : ℝ) (c₂ : ℂ) (r₂ : ℝ) :
    inversiveDist c₁ r₁ c₂ (-r₂) = -inversiveDist c₁ r₁ c₂ r₂ := by
  unfold inversiveDist
  rw [neg_sq, mul_neg, div_neg]

/-- The Hermitian matrix of the circle `|z - c| = r`. -/
noncomputable def circleMatrix (c : ℂ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, -c; -conj c, ((‖c‖ ^ 2 - r ^ 2 : ℝ) : ℂ)]

/-- The circle matrix is Hermitian. -/
theorem circleMatrix_isHermitian (c : ℂ) (r : ℝ) : (circleMatrix c r).IsHermitian := by
  unfold circleMatrix
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- The value of the Hermitian form of `H` on the vector `(z, 1)`. -/
def hermValue (H : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  conj z * H 0 0 * z + conj z * H 0 1 + H 1 0 * z + H 1 1

/-- `hermValue H z` is the Hermitian form `v† H v` at `v = (z, 1)`. -/
theorem hermValue_eq_dotProduct (H : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    hermValue H z = star ![z, 1] ⬝ᵥ H *ᵥ ![z, 1] := by
  simp [hermValue, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- The Hermitian form of the circle matrix is `|z - c|² - r²`. -/
theorem hermValue_circleMatrix (c : ℂ) (r : ℝ) (z : ℂ) :
    hermValue (circleMatrix c r) z = ((‖z - c‖ ^ 2 - r ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [hermValue, circleMatrix, Complex.sq_norm, Complex.normSq_apply]
    ring
  · simp [hermValue, circleMatrix, Complex.sq_norm, Complex.normSq_apply]
    ring

/-- The Möbius transformation `z ↦ (M₀₀ z + M₀₁)/(M₁₀ z + M₁₁)`. -/
noncomputable def mobius (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1)

/-- Congruence `H ↦ Mᴴ H M` is the pull-back of the Hermitian form under the Möbius
transformation of `M`. -/
theorem hermValue_congr (M H : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ)
    (hz : M 1 0 * z + M 1 1 ≠ 0) :
    hermValue (Mᴴ * H * M) z =
      (Complex.normSq (M 1 0 * z + M 1 1) : ℂ) * hermValue H (mobius M z) := by
  have hz' : conj (M 1 0 * z + M 1 1) ≠ 0 := by
    rwa [Ne, map_eq_zero]
  rw [← Complex.mul_conj]
  unfold hermValue mobius
  rw [map_div₀]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def]
  field_simp
  simp only [map_add, map_mul]
  ring

/-- The polarization of the determinant on `2 × 2` matrices. -/
def detPair (H K : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  H 0 0 * K 1 1 + H 1 1 * K 0 0 - H 0 1 * K 1 0 - H 1 0 * K 0 1

/-- On the diagonal, `detPair` is twice the determinant. -/
theorem detPair_self (H : Matrix (Fin 2) (Fin 2) ℂ) : detPair H H = 2 * H.det := by
  rw [Matrix.det_fin_two]; unfold detPair; ring

/-- Under congruence by `M`, `detPair` is multiplied by `|det M|²`. -/
theorem detPair_congr (M H K : Matrix (Fin 2) (Fin 2) ℂ) :
    detPair (Mᴴ * H * M) (Mᴴ * K * M) = (Complex.normSq M.det : ℂ) * detPair H K := by
  rw [← Complex.mul_conj, Matrix.det_fin_two]
  unfold detPair
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def,
    map_sub, map_mul]
  ring

/-- `detPair` is bilinear. -/
theorem detPair_smul_smul (t u : ℂ) (H K : Matrix (Fin 2) (Fin 2) ℂ) :
    detPair (t • H) (u • K) = t * u * detPair H K := by
  unfold detPair
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- The determinant of the circle matrix is `-r²`. -/
theorem det_circleMatrix (c : ℂ) (r : ℝ) : (circleMatrix c r).det = -((r : ℂ) ^ 2) := by
  unfold circleMatrix
  rw [Matrix.det_fin_two_of]
  have : (c : ℂ) * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.sq_norm]
  push_cast at this ⊢
  linear_combination -this

/-- The polarized determinant of two circle matrices is `|c₁ - c₂|² - r₁² - r₂²`, the numerator of
the inversive distance. -/
theorem detPair_circleMatrix (c₁ : ℂ) (r₁ : ℝ) (c₂ : ℂ) (r₂ : ℝ) :
    detPair (circleMatrix c₁ r₁) (circleMatrix c₂ r₂) =
      ((‖c₁ - c₂‖ ^ 2 - r₁ ^ 2 - r₂ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [detPair, circleMatrix, Complex.sq_norm, Complex.normSq_apply]
    ring
  · simp [detPair, circleMatrix, Complex.sq_norm, Complex.normSq_apply]
    ring

/-- The oriented disk with centre `c` and signed radius `r ≠ 0`: the open disk `|z - c| < r` if
`r > 0`, and the exterior `|z - c| > -r` of the closed disk if `r < 0`. -/
def orientedDisk (c : ℂ) (r : ℝ) : Set ℂ := {z | (‖z - c‖ ^ 2 - r ^ 2) / r < 0}

/-- Membership in an oriented disk, unfolded. -/
theorem mem_orientedDisk_iff {c : ℂ} {r : ℝ} {z : ℂ} :
    z ∈ orientedDisk c r ↔ (‖z - c‖ ^ 2 - r ^ 2) / r < 0 := Iff.rfl

/-- For a positive radius the oriented disk is the open disk. -/
theorem mem_orientedDisk_of_pos {c : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} :
    z ∈ orientedDisk c r ↔ ‖z - c‖ < r := by
  rw [mem_orientedDisk_iff, div_lt_iff₀ hr, zero_mul, sub_neg, sq_lt_sq₀ (norm_nonneg _) hr.le]

/-- For a negative radius the oriented disk is the exterior of the closed disk. -/
theorem mem_orientedDisk_neg {c : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} :
    z ∈ orientedDisk c (-r) ↔ r < ‖z - c‖ := by
  rw [mem_orientedDisk_iff, neg_sq, div_neg, neg_lt_zero, div_pos_iff_of_pos_right hr, sub_pos,
    sq_lt_sq₀ hr.le (norm_nonneg _)]

/-- Real-coordinate formula for the Hermitian form of a Hermitian matrix. -/
theorem hermValue_re {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : K.IsHermitian) (z : ℂ) :
    (hermValue K z).re =
      (K 0 0).re * Complex.normSq z + 2 * (z.re * (K 0 1).re + z.im * (K 0 1).im) +
        (K 1 1).re := by
  have h10 : K 1 0 = conj (K 0 1) := (hK.apply 1 0).symm
  have h00 : (K 0 0).im = 0 := Complex.conj_eq_iff_im.mp (hK.apply 0 0)
  unfold hermValue
  rw [h10]
  simp [Complex.normSq_apply, h00]
  ring

private theorem hermValue_re_eq_zero_of_mem_circle {K : Matrix (Fin 2) (Fin 2) ℂ}
    {c : ℂ} {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) (z₀ : ℂ)
    (h : ∀ z, z ≠ z₀ → (z ∈ orientedDisk c r ↔ (hermValue K z).re / r' < 0))
    {z₁ : ℂ} (hz₁ : ‖z₁ - c‖ ^ 2 = r ^ 2) : (hermValue K z₁).re = 0 := by
  have hu : z₁ - c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz₁
    have : r ^ 2 = 0 := by rw [← hz₁]; ring
    exact hr ((pow_eq_zero_iff two_ne_zero).mp this)
  have hεpos : 0 < |r| := abs_pos.mpr hr
  -- the path through `z₁` along the ray from the centre
  set γ : ℝ → ℂ := fun ξ => c + ((1 + ξ / r : ℝ) : ℂ) * (z₁ - c) with hγ
  have hγ0 : γ 0 = z₁ := by simp [hγ]
  have hnorm : ∀ ξ, (‖γ ξ - c‖ ^ 2 - r ^ 2) / r = ξ * (2 + ξ / r) := by
    intro ξ
    have : γ ξ - c = ((1 + ξ / r : ℝ) : ℂ) * (z₁ - c) := by simp [hγ]
    rw [this, norm_mul, Complex.norm_real, mul_pow, hz₁, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hfac : ∀ ξ, -|r| < ξ → ξ < |r| → 0 < 2 + ξ / r := by
    intro ξ h1 h2
    have : |ξ / r| < 1 := by
      rw [abs_div, div_lt_one hεpos, abs_lt]
      exact ⟨h1, h2⟩
    have := (abs_lt.mp this).1
    linarith
  set F : ℝ → ℝ := fun ξ => (hermValue K (γ ξ)).re / r' with hFdef
  have hFc : Continuous F := by
    have hγc : Continuous γ := by
      rw [hγ]
      fun_prop
    have hconj : Continuous fun ξ => conj (γ ξ) := Complex.continuous_conj.comp hγc
    have : Continuous fun ξ => hermValue K (γ ξ) := by
      unfold hermValue
      fun_prop
    exact (Complex.continuous_re.comp this).div_const r'
  have hS : ({ξ | γ ξ = z₀} : Set ℝ).Subsingleton := by
    intro ξ hξ ξ' hξ'
    have h1 : γ ξ = γ ξ' := (show γ ξ = z₀ from hξ).trans (show γ ξ' = z₀ from hξ').symm
    simp only [hγ, add_right_inj] at h1
    have h2 := mul_right_cancel₀ hu h1
    have h3 : 1 + ξ / r = 1 + ξ' / r := by exact_mod_cast h2
    have h4 : ξ / r = ξ' / r := by linarith
    field_simp at h4
    exact h4
  have hF0 : F 0 = 0 := by
    refine eq_zero_of_sign_change hFc hεpos hS ?_ ?_
    · intro ξ h1 h2 h3
      refine (h (γ ξ) h3).mp ?_
      rw [mem_orientedDisk_iff, hnorm]
      exact mul_neg_of_neg_of_pos h2 (hfac ξ h1 (by linarith))
    · intro ξ h1 h2 h3
      rw [← not_lt]
      intro hlt
      have := (h (γ ξ) h3).mpr hlt
      rw [mem_orientedDisk_iff, hnorm] at this
      have hpos : 0 < ξ * (2 + ξ / r) := mul_pos h1 (hfac ξ (by linarith) h2)
      linarith
  simp only [hFdef, hγ0] at hF0
  rcases div_eq_zero_iff.mp hF0 with h0 | h0
  · exact h0
  · exact absurd h0 hr'



/-- The Hermitian form is linear in the matrix. -/
theorem hermValue_smul (t : ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    hermValue (t • H) z = t * hermValue H z := by
  unfold hermValue
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- A Hermitian form whose negative set is an oriented disk (up to one exceptional point) is a
real multiple of the matrix of the boundary circle; the sign of the factor is fixed by the
orientations. -/
theorem eq_smul_circleMatrix_of_neg_iff {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : K.IsHermitian)
    {c : ℂ} {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) (z₀ : ℂ)
    (h : ∀ z, z ≠ z₀ → (z ∈ orientedDisk c r ↔ (hermValue K z).re / r' < 0)) :
    ∃ t : ℝ, 0 < t * r * r' ∧ K = (t : ℂ) • circleMatrix c r := by
  have hcirc : ∀ z₁ : ℂ, ‖z₁ - c‖ ^ 2 = r ^ 2 → (hermValue K z₁).re = 0 :=
    fun z₁ hz₁ => hermValue_re_eq_zero_of_mem_circle hr hr' z₀ h hz₁
  have e1 := hcirc (c + (r : ℂ)) (by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, sq_abs])
  have e2 := hcirc (c - (r : ℂ)) (by
    rw [show c - (r : ℂ) - c = -(r : ℂ) by ring, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      sq_abs])
  have e3 := hcirc (c + (r : ℂ) * Complex.I) (by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, sq_abs])
  rw [hermValue_re hK] at e1 e2 e3
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im] at e1 e2 e3
  have h10 : K 1 0 = conj (K 0 1) := (hK.apply 1 0).symm
  have h00 : (K 0 0).im = 0 := Complex.conj_eq_iff_im.mp (hK.apply 0 0)
  have h11 : (K 1 1).im = 0 := Complex.conj_eq_iff_im.mp (hK.apply 1 1)
  have hb1 : (K 0 1).re = -((K 0 0).re * c.re) := by
    have : r * ((K 0 1).re + (K 0 0).re * c.re) = 0 := by
      linear_combination (1 / 4 : ℝ) * e1 - (1 / 4 : ℝ) * e2
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hr
    · linarith
  have hb2 : (K 0 1).im = -((K 0 0).re * c.im) := by
    have : r * ((K 0 1).im + (K 0 0).re * c.im) = 0 := by
      linear_combination (1 / 2 : ℝ) * e3 - (1 / 4 : ℝ) * e1 - (1 / 4 : ℝ) * e2
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hr
    · linarith
  have hnc : ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hdd : (K 1 1).re = (K 0 0).re * (‖c‖ ^ 2 - r ^ 2) := by
    rw [hnc]
    linear_combination (1 / 2 : ℝ) * e1 + (1 / 2 : ℝ) * e2 - 2 * c.re * hb1 - 2 * c.im * hb2
  have hKeq : K = ((K 0 0).re : ℂ) • circleMatrix c r := by
    ext i j
    fin_cases i <;> fin_cases j
    · apply Complex.ext <;> simp [circleMatrix, h00]
    · apply Complex.ext <;> simp [circleMatrix, hb1, hb2]
    · show K 1 0 = _
      rw [h10]
      apply Complex.ext <;> simp [circleMatrix, hb1, hb2]
    · have e11 : circleMatrix c r 1 1 = ((‖c‖ ^ 2 - r ^ 2 : ℝ) : ℂ) := rfl
      show K 1 1 = ((K 0 0).re : ℂ) * circleMatrix c r 1 1
      rw [e11, ← Complex.ofReal_mul, ← hdd]
      exact Complex.ext (by simp) (by simp [h11])
  obtain ⟨a, ha⟩ : ∃ a : ℝ, K = (a : ℂ) • circleMatrix c r := ⟨_, hKeq⟩
  refine ⟨a, ?_, ha⟩
  -- the sign of the factor, from one test point inside and one outside the circle
  have hval : ∀ z, (hermValue K z).re = a * (‖z - c‖ ^ 2 - r ^ 2) := by
    intro z
    rw [ha, hermValue_smul, hermValue_circleMatrix, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hpt : ∀ ρ : ℝ, ρ ≠ 0 → ∃ z, z ≠ z₀ ∧ ‖z - c‖ ^ 2 = ρ ^ 2 := by
    intro ρ hρ
    by_cases hz : c + (ρ : ℂ) = z₀
    · refine ⟨c - (ρ : ℂ), ?_, ?_⟩
      · intro hz'
        have : (ρ : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * hz - (1 / 2 : ℂ) * hz'
        exact hρ (by exact_mod_cast this)
      · rw [show c - (ρ : ℂ) - c = -(ρ : ℂ) by ring, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
    · exact ⟨c + (ρ : ℂ), hz, by
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, sq_abs]⟩
  have hr2 : 0 < r ^ 2 := by positivity
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · -- `r < 0`: use a point outside the circle
    obtain ⟨z, hz, hzn⟩ := hpt (2 * r) (by positivity)
    have hiff := h z hz
    rw [mem_orientedDisk_iff, hval, hzn, div_neg_iff_mul_neg hr, div_neg_iff_mul_neg hr'] at hiff
    have h1 : a * ((2 * r) ^ 2 - r ^ 2) * r' < 0 := hiff.mp (by nlinarith)
    have h2 : a * r' < 0 := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [mul_nonneg hcon hr2.le]
    have := mul_pos_of_neg_of_neg h2 hneg
    linarith
  · -- `0 < r`: use a point inside the circle
    obtain ⟨z, hz, hzn⟩ := hpt (r / 2) (by positivity)
    have hiff := h z hz
    rw [mem_orientedDisk_iff, hval, hzn, div_neg_iff_mul_neg hr, div_neg_iff_mul_neg hr'] at hiff
    have h1 : a * ((r / 2) ^ 2 - r ^ 2) * r' < 0 := hiff.mp (by nlinarith)
    have h2 : 0 < a * r' := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [mul_nonneg (neg_nonneg.mpr hcon) hr2.le]
    have := mul_pos h2 hpos
    linarith

/-- **Möbius invariance of the inversive distance, matrix form.**  If congruence by an invertible
matrix `M` takes the circle matrices of `(c₁', r₁')`, `(c₂', r₂')` to real multiples `t₁`, `t₂`
of the circle matrices of `(c₁, r₁)`, `(c₂, r₂)`, with the signs of `tᵢ` matching the
orientations (`tᵢ rᵢ rᵢ' > 0`; radii are signed), then the inversive distances agree. -/
theorem inversiveDist_eq_of_congr {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0)
    {c₁ c₂ c₁' c₂' : ℂ} {r₁ r₂ r₁' r₂' t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁ * r₁ * r₁') (ht₂ : 0 < t₂ * r₂ * r₂')
    (h₁ : Mᴴ * circleMatrix c₁' r₁' * M = (t₁ : ℂ) • circleMatrix c₁ r₁)
    (h₂ : Mᴴ * circleMatrix c₂' r₂' * M = (t₂ : ℂ) • circleMatrix c₂ r₂) :
    inversiveDist c₁' r₁' c₂' r₂' = inversiveDist c₁ r₁ c₂ r₂ := by
  have hδ : 0 < Complex.normSq M.det := Complex.normSq_pos.mpr hM
  -- determinants
  have hdet : ∀ {c c' : ℂ} {r r' t : ℝ},
      Mᴴ * circleMatrix c' r' * M = (t : ℂ) • circleMatrix c r →
        Complex.normSq M.det * r' ^ 2 = t ^ 2 * r ^ 2 := by
    intro c c' r r' t h
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul,
      det_circleMatrix, det_circleMatrix, Fintype.card_fin, Complex.star_def] at h'
    have h'' : ((Complex.normSq M.det * r' ^ 2 : ℝ) : ℂ) = ((t ^ 2 * r ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.mul_conj]
      linear_combination -h'
    exact_mod_cast h''
  have hd₁ := hdet h₁
  have hd₂ := hdet h₂
  -- polarized determinants
  have hpair : Complex.normSq M.det * (‖c₁' - c₂'‖ ^ 2 - r₁' ^ 2 - r₂' ^ 2) =
      t₁ * t₂ * (‖c₁ - c₂‖ ^ 2 - r₁ ^ 2 - r₂ ^ 2) := by
    have h' := detPair_congr M (circleMatrix c₁' r₁') (circleMatrix c₂' r₂')
    rw [h₁, h₂, detPair_smul_smul, detPair_circleMatrix, detPair_circleMatrix] at h'
    exact_mod_cast h'.symm
  -- nonvanishing
  have hr₁ : r₁ ≠ 0 := by rintro rfl; simp at ht₁
  have hr₂ : r₂ ≠ 0 := by rintro rfl; simp at ht₂
  have hr₁' : r₁' ≠ 0 := by rintro rfl; simp at ht₁
  have hr₂' : r₂' ≠ 0 := by rintro rfl; simp at ht₂
  have ht₁0 : t₁ ≠ 0 := by rintro rfl; simp at ht₁
  have ht₂0 : t₂ ≠ 0 := by rintro rfl; simp at ht₂
  -- `δ r₁' r₂' = t₁ t₂ r₁ r₂`
  have hXY : Complex.normSq M.det * (r₁' * r₂') = t₁ * t₂ * (r₁ * r₂) := by
    have hsq : (Complex.normSq M.det * (r₁' * r₂')) ^ 2 = (t₁ * t₂ * (r₁ * r₂)) ^ 2 := by
      linear_combination (Complex.normSq M.det * r₂' ^ 2) * hd₁ + (t₁ ^ 2 * r₁ ^ 2) * hd₂
    have hprod : 0 < (Complex.normSq M.det * (r₁' * r₂')) * (t₁ * t₂ * (r₁ * r₂)) := by
      have := mul_pos hδ (mul_pos ht₁ ht₂)
      linarith
    have hfac : (Complex.normSq M.det * (r₁' * r₂') - t₁ * t₂ * (r₁ * r₂)) *
        (Complex.normSq M.det * (r₁' * r₂') + t₁ * t₂ * (r₁ * r₂)) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with h0 | h0
    · linarith
    · exfalso
      have : Complex.normSq M.det * (r₁' * r₂') = -(t₁ * t₂ * (r₁ * r₂)) := by linarith
      rw [this] at hprod
      nlinarith [sq_nonneg (t₁ * t₂ * (r₁ * r₂))]
  unfold inversiveDist
  rw [div_eq_div_iff (by positivity) (by positivity)]
  apply mul_left_cancel₀ (mul_ne_zero hδ.ne' (mul_ne_zero ht₁0 ht₂0))
  linear_combination (2 * t₁ * t₂ * r₁ * r₂) * hpair -
    (2 * t₁ * t₂ * (‖c₁ - c₂‖ ^ 2 - r₁ ^ 2 - r₂ ^ 2)) * hXY

/-- **Möbius invariance of the inversive distance.**  If the Möbius transformation of an
invertible matrix `M` maps the oriented disk `(cᵢ, rᵢ)` to the oriented disk `(cᵢ', rᵢ')`
(`i = 1, 2`; signed radii, a negative radius meaning the exterior of the circle), then the two
pairs of circles have the same inversive distance. -/
theorem inversiveDist_mobius {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0)
    {c₁ c₂ c₁' c₂' : ℂ} {r₁ r₂ r₁' r₂' : ℝ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₁' : r₁' ≠ 0) (hr₂' : r₂' ≠ 0)
    (h₁ : ∀ z, M 1 0 * z + M 1 1 ≠ 0 →
      (z ∈ orientedDisk c₁ r₁ ↔ mobius M z ∈ orientedDisk c₁' r₁'))
    (h₂ : ∀ z, M 1 0 * z + M 1 1 ≠ 0 →
      (z ∈ orientedDisk c₂ r₂ ↔ mobius M z ∈ orientedDisk c₂' r₂')) :
    inversiveDist c₁' r₁' c₂' r₂' = inversiveDist c₁ r₁ c₂ r₂ := by
  -- the pole of the transformation
  have hpole : ∀ z, z ≠ -M 1 1 / M 1 0 → M 1 0 * z + M 1 1 ≠ 0 := by
    intro z hz h0
    by_cases hc : M 1 0 = 0
    · rw [hc, zero_mul, zero_add] at h0
      rw [Matrix.det_fin_two, hc, h0] at hM
      simp at hM
    · apply hz
      rw [eq_div_iff hc]
      linear_combination h0
  have key : ∀ {c c' : ℂ} {r r' : ℝ}, r ≠ 0 → r' ≠ 0 →
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (z ∈ orientedDisk c r ↔ mobius M z ∈ orientedDisk c' r')) →
        ∃ t : ℝ, 0 < t * r * r' ∧ Mᴴ * circleMatrix c' r' * M = (t : ℂ) • circleMatrix c r := by
    intro c c' r r' hr hr' h
    refine eq_smul_circleMatrix_of_neg_iff
      (Matrix.isHermitian_conjTranspose_mul_mul M (circleMatrix_isHermitian c' r')) hr hr'
      (-M 1 1 / M 1 0) ?_
    intro z hz
    have hz' := hpole z hz
    rw [h z hz', hermValue_congr M _ z hz', hermValue_circleMatrix, Complex.re_ofReal_mul,
      Complex.ofReal_re, pos_mul_div_neg_iff (Complex.normSq_pos.mpr hz'), mem_orientedDisk_iff]
  obtain ⟨t₁, ht₁, e₁⟩ := key hr₁ hr₁' h₁
  obtain ⟨t₂, ht₂, e₂⟩ := key hr₂ hr₂' h₂
  exact inversiveDist_eq_of_congr hM ht₁ ht₂ e₁ e₂

/-- Second evaluation of the paper: two circles of equal radius `a` with opposite centres `±p`
have inversive distance `(2|p|² - a²)/a²`. -/
theorem inversiveDist_opposite (p : ℂ) {a : ℝ} (ha : a ≠ 0) :
    inversiveDist p a (-p) a = (2 * ‖p‖ ^ 2 - a ^ 2) / a ^ 2 := by
  unfold inversiveDist
  have : ‖p - -p‖ ^ 2 = 4 * ‖p‖ ^ 2 := by
    rw [show p - -p = (2 : ℂ) * p by ring, norm_mul, mul_pow]
    norm_num
  rw [this]
  field_simp
  ring

/-- Third evaluation of the paper: the unit circle, oriented as the boundary of the exterior
region `{|w| > 1}` (signed radius `-1`), and a circle of radius `a` centred at `p` have inversive
distance `(1 - |p|² + a²)/(2a)`. -/
theorem inversiveDist_unit_exterior (p : ℂ) (a : ℝ) :
    inversiveDist 0 (-1) p a = (1 - ‖p‖ ^ 2 + a ^ 2) / (2 * a) := by
  unfold inversiveDist
  rw [zero_sub, norm_neg, show (2 : ℝ) * -1 * a = -(2 * a) by ring, div_neg, ← neg_div]
  congr 1
  ring

/-! ### (c) Normal form of the three-disk configuration -/

/-- `C = 3/(2s²) - 1`: the inversive distance of two of the three disks of radius `s` centred at
the cube roots of unity (Sec. S4). -/
noncomputable def threeDiskC (s : ℝ) : ℝ := 3 / (2 * s ^ 2) - 1

/-- `a = [C + √((C+1)(C-1/2))]⁻¹`: the radius of the two inner disks in the normal form, as a
function of the inversive distance `C` (Sec. S4). -/
noncomputable def innerRadius (C : ℝ) : ℝ := (C + √((C + 1) * (C - 1 / 2)))⁻¹

/-- `d = a √((C+1)/2)`: the distance from the origin of the centres of the two inner disks in the
normal form (Sec. S4). -/
noncomputable def innerDist (C : ℝ) : ℝ := innerRadius C * √((C + 1) / 2)

/-- `κ = √(1 - s²)`: the points `±κ` are the intersections of the real axis with the circle
`|z| = κ` orthogonal to the three circles `|z - ωʲ| = s`; `κ` is the pole of `normalMap`. -/
noncomputable def normalKappa (s : ℝ) : ℝ := √(1 - s ^ 2)

/-- `μ = (1 + s - κ)/(1 + s + κ)`, the normalisation making the image of `|z - 1| = s` the unit
circle. -/
noncomputable def normalMu (s : ℝ) : ℝ := (1 + s - normalKappa s) / (1 + s + normalKappa s)

/-- The Möbius transformation `M z = i μ (z + κ)/(z - κ)` bringing the three-disk configuration
to its normal form. -/
noncomputable def normalMap (s : ℝ) (z : ℂ) : ℂ :=
  Complex.I * (normalMu s : ℂ) * (z + (normalKappa s : ℂ)) / (z - (normalKappa s : ℂ))

/-- `normalMap` with all definitions unfolded: `M z = i μ (z + κ)/(z - κ)`, `κ = √(1 - s²)`,
`μ = (1 + s - κ)/(1 + s + κ)`. -/
theorem normalMap_apply (s : ℝ) (z : ℂ) :
    normalMap s z =
      Complex.I * (((1 + s - √(1 - s ^ 2)) / (1 + s + √(1 - s ^ 2)) : ℝ) : ℂ) *
        (z + ((√(1 - s ^ 2) : ℝ) : ℂ)) / (z - ((√(1 - s ^ 2) : ℝ) : ℂ)) := rfl

section params

variable {C : ℝ}

/-- `a > 0`. -/
theorem innerRadius_pos (hC : 1 / 2 ≤ C) : 0 < innerRadius C := by
  unfold innerRadius
  have := Real.sqrt_nonneg ((C + 1) * (C - 1 / 2))
  exact inv_pos.mpr (by linarith)

/-- `d² = a² (C + 1)/2`. -/
theorem innerDist_sq (hC : 1 / 2 ≤ C) : innerDist C ^ 2 = innerRadius C ^ 2 * ((C + 1) / 2) := by
  unfold innerDist
  rw [mul_pow, Real.sq_sqrt (by linarith)]

/-- the quadratic equation satisfied by the inner radius: `(C - 1) a² + 4 C a - 2 = 0`. -/
theorem innerRadius_quadratic (hC : 1 / 2 ≤ C) :
    (C - 1) * innerRadius C ^ 2 + 4 * C * innerRadius C - 2 = 0 := by
  have hR0 := Real.sqrt_nonneg ((C + 1) * (C - 1 / 2))
  have hR2 : √((C + 1) * (C - 1 / 2)) ^ 2 = (C + 1) * (C - 1 / 2) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  unfold innerRadius
  generalize √((C + 1) * (C - 1 / 2)) = R at hR0 hR2 ⊢
  have hx : C + R ≠ 0 := by linarith
  field_simp
  linear_combination (-2 : ℝ) * hR2

/-- `(2d² - a²)/a² = C`: inversive distance of the two inner circles. -/
theorem inversive_inner_param (hC : 1 / 2 ≤ C) :
    (2 * innerDist C ^ 2 - innerRadius C ^ 2) / innerRadius C ^ 2 = C := by
  have ha := innerRadius_pos hC
  rw [innerDist_sq hC]
  field_simp
  ring

/-- `(1 - d² + a²)/(2a) = C`: inversive distance of an inner circle and the unit circle. -/
theorem inversive_outer_param (hC : 1 / 2 ≤ C) :
    (1 - innerDist C ^ 2 + innerRadius C ^ 2) / (2 * innerRadius C) = C := by
  have ha := innerRadius_pos hC
  have hq := innerRadius_quadratic hC
  rw [innerDist_sq hC, div_eq_iff (by positivity)]
  linear_combination (-1 / 2 : ℝ) * hq

/-- `a < 1` for `C > 1`. -/
theorem innerRadius_lt_one (hC : 1 < C) : innerRadius C < 1 := by
  unfold innerRadius
  have := Real.sqrt_nonneg ((C + 1) * (C - 1 / 2))
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- `d > 0`. -/
theorem innerDist_pos (hC : 1 / 2 ≤ C) : 0 < innerDist C := by
  unfold innerDist
  exact mul_pos (innerRadius_pos hC) (Real.sqrt_pos.mpr (by linarith))

/-- `a < d` for `C > 1`: the two inner disks are disjoint and do not contain the origin. -/
theorem innerRadius_lt_innerDist (hC : 1 < C) : innerRadius C < innerDist C := by
  have ha := innerRadius_pos (by linarith : (1 : ℝ) / 2 ≤ C)
  unfold innerDist
  have h1 : (1 : ℝ) < √((C + 1) / 2) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  nlinarith

/-- `d + a < 1` for `C > 1`: the inner disks lie inside the unit disk. -/
theorem innerDist_add_innerRadius_lt_one (hC : 1 < C) : innerDist C + innerRadius C < 1 := by
  have hC' : (1 : ℝ) / 2 ≤ C := by linarith
  have ha := innerRadius_pos hC'
  have ha1 := innerRadius_lt_one hC
  have hd := innerDist_pos hC'
  have ho := inversive_outer_param hC'
  rw [div_eq_iff (by positivity)] at ho
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith

/-- The parameters `a`, `d` are determined by the two inversive-distance equations. -/
theorem inversive_params_unique {a d : ℝ} (hC : 1 < C) (ha : 0 < a) (hd : 0 < d)
    (h1 : (2 * d ^ 2 - a ^ 2) / a ^ 2 = C) (h2 : (1 - d ^ 2 + a ^ 2) / (2 * a) = C) :
    a = innerRadius C ∧ d = innerDist C := by
  have hC' : (1 : ℝ) / 2 ≤ C := by linarith
  have ha0 := innerRadius_pos hC'
  have hd0 := innerDist_pos hC'
  have hq0 := innerRadius_quadratic hC'
  rw [div_eq_iff (by positivity)] at h1 h2
  have hd2 : d ^ 2 = a ^ 2 * ((C + 1) / 2) := by linear_combination (1 / 2 : ℝ) * h1
  have hq : (C - 1) * a ^ 2 + 4 * C * a - 2 = 0 := by
    linear_combination (-2 : ℝ) * h2 - 2 * hd2
  have hfac : (a - innerRadius C) * ((C - 1) * (a + innerRadius C) + 4 * C) = 0 := by
    linear_combination hq - hq0
  have hpos : 0 < (C - 1) * (a + innerRadius C) + 4 * C := by
    have : 0 < (C - 1) * (a + innerRadius C) := mul_pos (by linarith) (by linarith)
    linarith
  have haeq : a = innerRadius C := by
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · exact absurd h hpos.ne'
  refine ⟨haeq, ?_⟩
  have : d ^ 2 = innerDist C ^ 2 := by rw [hd2, innerDist_sq hC', haeq]
  exact (sq_eq_sq₀ hd.le hd0.le).mp this

/-- For `0 < s < √3/2` (disjoint disks) the inversive distance `C = 3/(2s²) - 1` exceeds `1`. -/
theorem one_lt_threeDiskC {s : ℝ} (hs0 : 0 < s) (hs : s < √3 / 2) : 1 < threeDiskC s := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hs2 : s ^ 2 < 3 / 4 := by nlinarith
  unfold threeDiskC
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  linarith

end params

section scalars

variable {s : ℝ}

/-- `κ² = 1 - s²`. -/
theorem normalKappa_sq (hs0 : 0 < s) (hs1 : s < 1) : normalKappa s ^ 2 = 1 - s ^ 2 :=
  Real.sq_sqrt (by nlinarith)

/-- `κ > 0`. -/
theorem normalKappa_pos (hs0 : 0 < s) (hs1 : s < 1) : 0 < normalKappa s :=
  Real.sqrt_pos.mpr (by nlinarith)

/-- `κ < 1`. -/
theorem normalKappa_lt_one (hs0 : 0 < s) (hs1 : s < 1) : normalKappa s < 1 := by
  have h1 := normalKappa_sq hs0 hs1
  have h2 := normalKappa_pos hs0 hs1
  nlinarith

/-- `κ > 1/2` when the three disks are disjoint. -/
theorem half_lt_normalKappa (hs0 : 0 < s) (hs : s < √3 / 2) : 1 / 2 < normalKappa s := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hs2 : s ^ 2 < 3 / 4 := by nlinarith
  unfold normalKappa
  rw [show (1 / 2 : ℝ) = √(1 / 4) by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

private theorem lt_one_of_lt_sqrt_three_div_two (hs : s < √3 / 2) : s < 1 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  nlinarith

/-- `μ = (1 + s - κ)/(1 + s + κ) = s/(1 + κ)`. -/
theorem normalMu_eq (hs0 : 0 < s) (hs1 : s < 1) : normalMu s = s / (1 + normalKappa s) := by
  have h1 := normalKappa_sq hs0 hs1
  have h2 := normalKappa_pos hs0 hs1
  unfold normalMu
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -h1

/-- `μ > 0`. -/
theorem normalMu_pos (hs0 : 0 < s) (hs1 : s < 1) : 0 < normalMu s := by
  rw [normalMu_eq hs0 hs1]
  have h2 := normalKappa_pos hs0 hs1
  positivity

/-- `μ² = (1 - κ)/(1 + κ)`. -/
theorem normalMu_sq (hs0 : 0 < s) (hs1 : s < 1) :
    normalMu s ^ 2 = (1 - normalKappa s) / (1 + normalKappa s) := by
  have h1 := normalKappa_sq hs0 hs1
  have h2 := normalKappa_pos hs0 hs1
  rw [normalMu_eq hs0 hs1, div_pow, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (1 + normalKappa s) * h1

/-- `μ < 1`. -/
theorem normalMu_lt_one (hs0 : 0 < s) (hs1 : s < 1) : normalMu s < 1 := by
  have h2 := normalKappa_pos hs0 hs1
  have h3 := normalMu_sq hs0 hs1
  have h4 := normalMu_pos hs0 hs1
  have : normalMu s ^ 2 < 1 := by
    rw [h3, div_lt_one (by positivity)]; linarith
  nlinarith

/-- `√((C+1)(C-1/2)) = 3κ/(2s²)` for `C = 3/(2s²) - 1`. -/
theorem sqrt_threeDiskC (hs0 : 0 < s) (hs1 : s < 1) :
    √((threeDiskC s + 1) * (threeDiskC s - 1 / 2)) = 3 * normalKappa s / (2 * s ^ 2) := by
  have h1 := normalKappa_sq hs0 hs1
  have h2 := normalKappa_pos hs0 hs1
  have : (threeDiskC s + 1) * (threeDiskC s - 1 / 2) = (3 * normalKappa s / (2 * s ^ 2)) ^ 2 := by
    unfold threeDiskC
    field_simp
    linear_combination (-9) * h1
  rw [this, Real.sqrt_sq (by positivity)]

/-- closed form of the inner radius: `a = 2(1-κ)/(2κ+1)`. -/
theorem innerRadius_threeDiskC (hs0 : 0 < s) (hs1 : s < 1) :
    innerRadius (threeDiskC s) = 2 * (1 - normalKappa s) / (2 * normalKappa s + 1) := by
  have h1 := normalKappa_sq hs0 hs1
  have h2 := normalKappa_pos hs0 hs1
  have h3 := normalKappa_lt_one hs0 hs1
  unfold innerRadius
  rw [sqrt_threeDiskC hs0 hs1, inv_eq_iff_eq_inv, inv_div]
  unfold threeDiskC
  field_simp
  linear_combination (-3) * h1

/-- closed form of the inner distance: `d = √3 (1-κ)/(s (2κ+1))`. -/
theorem innerDist_threeDiskC (hs0 : 0 < s) (hs1 : s < 1) :
    innerDist (threeDiskC s) = √3 * (1 - normalKappa s) / (s * (2 * normalKappa s + 1)) := by
  have h2 := normalKappa_pos hs0 hs1
  unfold innerDist
  rw [innerRadius_threeDiskC hs0 hs1]
  have : √((threeDiskC s + 1) / 2) = √3 / (2 * s) := by
    have : (threeDiskC s + 1) / 2 = 3 / (2 * s) ^ 2 := by
      unfold threeDiskC; field_simp; ring
    rw [this, Real.sqrt_div (by norm_num), Real.sqrt_sq (by positivity)]
  rw [this]
  field_simp

end scalars

section map

variable {s : ℝ}

local notation "ω" => Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

private theorem exp_two_pi_div_three_re : (ω).re = -1 / 2 := by
  have : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private theorem exp_two_pi_div_three_im : (ω).im = √3 / 2 := by
  have : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private theorem exp_two_pi_div_three_sq : ω ^ 2 = conj ω := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · rw [sq, Complex.mul_re, Complex.conj_re, exp_two_pi_div_three_re, exp_two_pi_div_three_im]
    linear_combination (-1 / 4 : ℝ) * h3
  · rw [sq, Complex.mul_im, Complex.conj_im, exp_two_pi_div_three_re, exp_two_pi_div_three_im]
    ring

/-- Real-coordinate identity for `|iμ(z+κ) - p(z-κ)|² - a²|z-κ|²`. -/
theorem normalMap_num_identity (κ μ p a : ℝ) (z : ℂ) :
    Complex.normSq (Complex.I * (μ : ℂ) * (z + (κ : ℂ)) - (p : ℂ) * (z - (κ : ℂ))) -
        a ^ 2 * Complex.normSq (z - (κ : ℂ)) =
      (μ ^ 2 + p ^ 2 - a ^ 2) * (z.re ^ 2 + z.im ^ 2 + κ ^ 2) +
        2 * κ * (μ ^ 2 - p ^ 2 + a ^ 2) * z.re - 4 * κ * μ * p * z.im := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- `M z - p` as a single fraction. -/
theorem normalMap_sub (s : ℝ) {z : ℂ} (hz : z ≠ (normalKappa s : ℂ)) (p : ℂ) :
    normalMap s z - p =
      (Complex.I * (normalMu s : ℂ) * (z + (normalKappa s : ℂ)) - p * (z - (normalKappa s : ℂ))) /
        (z - (normalKappa s : ℂ)) := by
  have : z - (normalKappa s : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  unfold normalMap
  rw [eq_div_iff this, sub_mul, div_mul_cancel₀ _ this]

/-- `|M z - p|² - a²` in real coordinates, for real `p`. -/
theorem normSq_normalMap_sub (s : ℝ) {z : ℂ} (hz : z ≠ (normalKappa s : ℂ)) (p a : ℝ) :
    Complex.normSq (normalMap s z - (p : ℂ)) - a ^ 2 =
      ((normalMu s ^ 2 + p ^ 2 - a ^ 2) * (z.re ^ 2 + z.im ^ 2 + normalKappa s ^ 2) +
        2 * normalKappa s * (normalMu s ^ 2 - p ^ 2 + a ^ 2) * z.re -
          4 * normalKappa s * normalMu s * p * z.im) /
        Complex.normSq (z - (normalKappa s : ℂ)) := by
  have h0 : z - (normalKappa s : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  have hpos : 0 < Complex.normSq (z - (normalKappa s : ℂ)) := Complex.normSq_pos.mpr h0
  rw [normalMap_sub s hz, map_div₀, ← normalMap_num_identity, eq_div_iff hpos.ne', sub_mul,
    div_mul_cancel₀ _ hpos.ne']

/-- The positive factor `τ = 4κ(1-κ)/((1+κ)(2κ+1))` in the identities for the inner disks. -/
noncomputable def normalTau (s : ℝ) : ℝ :=
  4 * normalKappa s * (1 - normalKappa s) / ((1 + normalKappa s) * (2 * normalKappa s + 1))

/-- `τ > 0`. -/
theorem normalTau_pos (hs0 : 0 < s) (hs1 : s < 1) : 0 < normalTau s := by
  have h2 := normalKappa_pos hs0 hs1
  have h3 := normalKappa_lt_one hs0 hs1
  unfold normalTau
  have : 0 < 1 - normalKappa s := by linarith
  positivity

/-- The three scalar identities behind the normal form:
`μ² + d² - a² = τ`, `2κ(μ² - d² + a²) = τ`, `4κμd = √3 τ`. -/
theorem normal_scalar_identities (hs0 : 0 < s) (hs1 : s < 1) :
    normalMu s ^ 2 + innerDist (threeDiskC s) ^ 2 - innerRadius (threeDiskC s) ^ 2 = normalTau s ∧
    2 * normalKappa s *
      (normalMu s ^ 2 - innerDist (threeDiskC s) ^ 2 + innerRadius (threeDiskC s) ^ 2) =
        normalTau s ∧
    4 * normalKappa s * normalMu s * innerDist (threeDiskC s) = √3 * normalTau s := by
  have h1 := normalKappa_sq hs0 hs1
  have h2 := normalKappa_pos hs0 hs1
  have h3 := normalKappa_lt_one hs0 hs1
  have hr3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : 1 - normalKappa s ≠ 0 := by linarith
  have hs2 : s ^ 2 = (1 - normalKappa s) * (1 + normalKappa s) := by linear_combination h1
  have hd2 : innerDist (threeDiskC s) ^ 2 =
      3 * (1 - normalKappa s) / ((1 + normalKappa s) * (2 * normalKappa s + 1) ^ 2) := by
    rw [innerDist_threeDiskC hs0 hs1, div_pow, mul_pow, mul_pow, hr3, hs2]
    field_simp
  have hμd : normalMu s * innerDist (threeDiskC s) =
      √3 * (1 - normalKappa s) / ((1 + normalKappa s) * (2 * normalKappa s + 1)) := by
    rw [normalMu_eq hs0 hs1, innerDist_threeDiskC hs0 hs1]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [normalMu_sq hs0 hs1, hd2, innerRadius_threeDiskC hs0 hs1]
    unfold normalTau
    field_simp
    ring
  · rw [normalMu_sq hs0 hs1, hd2, innerRadius_threeDiskC hs0 hs1]
    unfold normalTau
    field_simp
    ring
  · rw [mul_assoc, hμd]
    unfold normalTau
    field_simp


/-- `1 - |M z|² = (1 - μ²)/|z - κ|² · (|z - 1|² - s²)`. -/
theorem normalMap_outer_identity (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ≠ (normalKappa s : ℂ)) :
    1 - Complex.normSq (normalMap s z) =
      (1 - normalMu s ^ 2) / Complex.normSq (z - (normalKappa s : ℂ)) *
        (Complex.normSq (z - 1) - s ^ 2) := by
  have h1 := normalKappa_sq hs0 hs1
  have h2 := normalKappa_pos hs0 hs1
  have h := normSq_normalMap_sub s hz 0 1
  rw [Complex.ofReal_zero, sub_zero] at h
  have hrel : normalKappa s * (normalMu s ^ 2 + 1) = 1 - normalMu s ^ 2 := by
    rw [normalMu_sq hs0 hs1]
    field_simp
    ring
  have e : 1 - Complex.normSq (normalMap s z) = -(Complex.normSq (normalMap s z) - 1 ^ 2) := by
    ring
  rw [e, h, Complex.normSq_apply (z - 1), Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, div_mul_eq_mul_div, ← neg_div]
  congr 1
  linear_combination (1 - normalMu s ^ 2) * h1 - 2 * z.re * hrel

/-- `|M z - d|² - a² = τ/|z - κ|² · (|z - ω|² - s²)`. -/
theorem normalMap_inner_identity (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ≠ (normalKappa s : ℂ)) :
    Complex.normSq (normalMap s z - (innerDist (threeDiskC s) : ℂ)) -
        innerRadius (threeDiskC s) ^ 2 =
      normalTau s / Complex.normSq (z - (normalKappa s : ℂ)) *
        (Complex.normSq (z - ω) - s ^ 2) := by
  have h1 := normalKappa_sq hs0 hs1
  have hr3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨F1, F2, F3⟩ := normal_scalar_identities hs0 hs1
  rw [normSq_normalMap_sub s hz, Complex.normSq_apply (z - ω), Complex.sub_re, Complex.sub_im,
    exp_two_pi_div_three_re, exp_two_pi_div_three_im, div_mul_eq_mul_div]
  congr 1
  linear_combination (z.re ^ 2 + z.im ^ 2 + normalKappa s ^ 2) * F1 + z.re * F2 - z.im * F3 +
    normalTau s * h1 - (normalTau s / 4) * hr3

/-- `|M z + d|² - a² = τ/|z - κ|² · (|z - ω̄|² - s²)`. -/
theorem normalMap_inner_identity' (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ≠ (normalKappa s : ℂ)) :
    Complex.normSq (normalMap s z + (innerDist (threeDiskC s) : ℂ)) -
        innerRadius (threeDiskC s) ^ 2 =
      normalTau s / Complex.normSq (z - (normalKappa s : ℂ)) *
        (Complex.normSq (z - conj ω) - s ^ 2) := by
  have h1 := normalKappa_sq hs0 hs1
  have hr3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨F1, F2, F3⟩ := normal_scalar_identities hs0 hs1
  have e : normalMap s z + (innerDist (threeDiskC s) : ℂ) =
      normalMap s z - ((-innerDist (threeDiskC s) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, normSq_normalMap_sub s hz, Complex.normSq_apply (z - conj ω), Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, exp_two_pi_div_three_re,
    exp_two_pi_div_three_im, div_mul_eq_mul_div]
  congr 1
  linear_combination (z.re ^ 2 + z.im ^ 2 + normalKappa s ^ 2) * F1 + z.re * F2 + z.im * F3 +
    normalTau s * h1 - (normalTau s / 4) * hr3


/-- `a > 0` for `0 < s < 1`. -/
theorem innerRadius_threeDiskC_pos (hs0 : 0 < s) (hs1 : s < 1) :
    0 < innerRadius (threeDiskC s) := by
  have h2 := normalKappa_pos hs0 hs1
  have h3 := normalKappa_lt_one hs0 hs1
  rw [innerRadius_threeDiskC hs0 hs1]
  have : 0 < 1 - normalKappa s := by linarith
  positivity

/-- `d > 0` for `0 < s < 1`. -/
theorem innerDist_threeDiskC_pos (hs0 : 0 < s) (hs1 : s < 1) :
    0 < innerDist (threeDiskC s) := by
  have h2 := normalKappa_pos hs0 hs1
  have h3 := normalKappa_lt_one hs0 hs1
  rw [innerDist_threeDiskC hs0 hs1]
  have : 0 < 1 - normalKappa s := by linarith
  positivity

private theorem normalMap_pos_factor (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ≠ (normalKappa s : ℂ)) :
    0 < (1 - normalMu s ^ 2) / Complex.normSq (z - (normalKappa s : ℂ)) ∧
      0 < normalTau s / Complex.normSq (z - (normalKappa s : ℂ)) := by
  have hpos : 0 < Complex.normSq (z - (normalKappa s : ℂ)) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)
  have hμ0 := normalMu_pos hs0 hs1
  have hμ1 := normalMu_lt_one hs0 hs1
  exact ⟨div_pos (by nlinarith) hpos, div_pos (normalTau_pos hs0 hs1) hpos⟩

/-- `M` maps the circle `|z - 1| = s` to the unit circle. -/
theorem normalMap_norm_eq_one_iff (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ≠ (normalKappa s : ℂ)) : ‖normalMap s z‖ = 1 ↔ ‖z - 1‖ = s := by
  have h := sign_transfer (normalMap_pos_factor hs0 hs1 hz).1 (normalMap_outer_identity hs0 hs1 hz)
  rw [norm_eq_iff_normSq_eq one_pos, norm_eq_iff_normSq_eq hs0, one_pow, eq_comm]
  exact h.2.1

/-- `M` maps the open disk `|z - 1| < s` (minus the pole) to the exterior of the unit circle. -/
theorem normalMap_one_lt_norm_iff (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ≠ (normalKappa s : ℂ)) : 1 < ‖normalMap s z‖ ↔ ‖z - 1‖ < s := by
  have h := sign_transfer (normalMap_pos_factor hs0 hs1 hz).1 (normalMap_outer_identity hs0 hs1 hz)
  rw [lt_norm_iff_lt_normSq one_pos, norm_lt_iff_normSq_lt hs0, one_pow]
  exact h.1

/-- `M` maps the exterior `|z - 1| > s` to the open unit disk. -/
theorem normalMap_norm_lt_one_iff (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ≠ (normalKappa s : ℂ)) : ‖normalMap s z‖ < 1 ↔ s < ‖z - 1‖ := by
  have h := sign_transfer (normalMap_pos_factor hs0 hs1 hz).1 (normalMap_outer_identity hs0 hs1 hz)
  rw [norm_lt_iff_normSq_lt one_pos, lt_norm_iff_lt_normSq hs0, one_pow]
  exact h.2.2

/-- `M` maps the disk `|z - ω| < s` to the disk `|w - d| < a`. -/
theorem normalMap_inner_disk_iff (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ≠ (normalKappa s : ℂ)) :
    ‖z - ω‖ < s ↔
      ‖normalMap s z - (innerDist (threeDiskC s) : ℂ)‖ < innerRadius (threeDiskC s) := by
  have h := sign_transfer (normalMap_pos_factor hs0 hs1 hz).2 (normalMap_inner_identity hs0 hs1 hz)
  rw [norm_lt_iff_normSq_lt (innerRadius_threeDiskC_pos hs0 hs1), norm_lt_iff_normSq_lt hs0]
  exact h.1.symm

/-- `M` maps the circle `|z - ω| = s` to the circle `|w - d| = a`. -/
theorem normalMap_inner_circle_iff (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ≠ (normalKappa s : ℂ)) :
    ‖z - ω‖ = s ↔
      ‖normalMap s z - (innerDist (threeDiskC s) : ℂ)‖ = innerRadius (threeDiskC s) := by
  have h := sign_transfer (normalMap_pos_factor hs0 hs1 hz).2 (normalMap_inner_identity hs0 hs1 hz)
  rw [norm_eq_iff_normSq_eq (innerRadius_threeDiskC_pos hs0 hs1), norm_eq_iff_normSq_eq hs0]
  exact h.2.1.symm

/-- `M` maps the disk `|z - ω²| < s` to the disk `|w + d| < a`. -/
theorem normalMap_inner_disk_iff' (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ≠ (normalKappa s : ℂ)) :
    ‖z - ω ^ 2‖ < s ↔
      ‖normalMap s z + (innerDist (threeDiskC s) : ℂ)‖ < innerRadius (threeDiskC s) := by
  have h := sign_transfer (normalMap_pos_factor hs0 hs1 hz).2 (normalMap_inner_identity' hs0 hs1 hz)
  rw [exp_two_pi_div_three_sq, norm_lt_iff_normSq_lt (innerRadius_threeDiskC_pos hs0 hs1),
    norm_lt_iff_normSq_lt hs0]
  exact h.1.symm

/-- `M` maps the circle `|z - ω²| = s` to the circle `|w + d| = a`. -/
theorem normalMap_inner_circle_iff' (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ≠ (normalKappa s : ℂ)) :
    ‖z - ω ^ 2‖ = s ↔
      ‖normalMap s z + (innerDist (threeDiskC s) : ℂ)‖ = innerRadius (threeDiskC s) := by
  have h := sign_transfer (normalMap_pos_factor hs0 hs1 hz).2 (normalMap_inner_identity' hs0 hs1 hz)
  rw [exp_two_pi_div_three_sq, norm_eq_iff_normSq_eq (innerRadius_threeDiskC_pos hs0 hs1),
    norm_eq_iff_normSq_eq hs0]
  exact h.2.1.symm

/-- `M` intertwines complex conjugation with the reflection `w ↦ -conj w` through the
imaginary axis. -/
theorem normalMap_conj (s : ℝ) (z : ℂ) : normalMap s (conj z) = -conj (normalMap s z) := by
  unfold normalMap
  rw [map_div₀, map_mul, map_mul, map_add, map_sub, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal]
  ring

/-- Every `w ≠ iμ = M(∞)` is a value of `M`. -/
theorem normalMap_surj (hs0 : 0 < s) (hs1 : s < 1) {w : ℂ}
    (hw : w ≠ Complex.I * (normalMu s : ℂ)) :
    ∃ z : ℂ, z ≠ (normalKappa s : ℂ) ∧ normalMap s z = w := by
  have hκ : (normalKappa s : ℂ) ≠ 0 := by
    exact_mod_cast (normalKappa_pos hs0 hs1).ne'
  have hμ : (normalMu s : ℂ) ≠ 0 := by
    exact_mod_cast (normalMu_pos hs0 hs1).ne'
  have hw' : w - Complex.I * (normalMu s : ℂ) ≠ 0 := sub_ne_zero.mpr hw
  have e1 : (normalKappa s : ℂ) * (w + Complex.I * normalMu s) / (w - Complex.I * normalMu s) -
      normalKappa s =
        2 * normalKappa s * Complex.I * normalMu s / (w - Complex.I * normalMu s) := by
    rw [eq_div_iff hw', sub_mul, div_mul_cancel₀ _ hw']; ring
  have e2 : (normalKappa s : ℂ) * (w + Complex.I * normalMu s) / (w - Complex.I * normalMu s) +
      normalKappa s = 2 * normalKappa s * w / (w - Complex.I * normalMu s) := by
    rw [eq_div_iff hw', add_mul, div_mul_cancel₀ _ hw']; ring
  have hne : 2 * (normalKappa s : ℂ) * Complex.I * normalMu s / (w - Complex.I * normalMu s) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hκ) Complex.I_ne_zero) hμ) hw'
  refine ⟨(normalKappa s : ℂ) * (w + Complex.I * normalMu s) / (w - Complex.I * normalMu s),
    ?_, ?_⟩
  · intro h
    rw [← sub_eq_zero, e1] at h
    exact hne h
  · unfold normalMap
    rw [e1, e2]
    field_simp

/-- First evaluation of the paper: two circles of radius `s` centred at two points at distance
`√3` (two distinct cube roots of unity) have inversive distance `3/(2s²) - 1`. -/
private theorem inversiveDist_of_dist_sq_three {c₁ c₂ : ℂ} (hc : ‖c₁ - c₂‖ ^ 2 = 3) {s : ℝ}
    (hs : s ≠ 0) : inversiveDist c₁ s c₂ s = threeDiskC s := by
  unfold inversiveDist threeDiskC
  rw [hc]
  field_simp
  ring

/-- First evaluation of the paper: the circles of radius `s` centred at the cube roots of unity
`1` and `ω = exp(2πi/3)` have inversive distance `3/(2s²) - 1`. -/
theorem inversiveDist_one_omega {s : ℝ} (hs : s ≠ 0) :
    inversiveDist 1 s ω s = 3 / (2 * s ^ 2) - 1 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine inversiveDist_of_dist_sq_three ?_ hs
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, exp_two_pi_div_three_re, exp_two_pi_div_three_im]
  linear_combination (1 / 4 : ℝ) * h3

/-- The circles of radius `s` centred at `1` and `ω²` have inversive distance `3/(2s²) - 1`. -/
theorem inversiveDist_one_omega_sq {s : ℝ} (hs : s ≠ 0) :
    inversiveDist 1 s (ω ^ 2) s = 3 / (2 * s ^ 2) - 1 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine inversiveDist_of_dist_sq_three ?_ hs
  rw [exp_two_pi_div_three_sq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
    exp_two_pi_div_three_re, exp_two_pi_div_three_im]
  linear_combination (1 / 4 : ℝ) * h3

/-- The circles of radius `s` centred at `ω` and `ω²` have inversive distance `3/(2s²) - 1`. -/
theorem inversiveDist_omega_omega_sq {s : ℝ} (hs : s ≠ 0) :
    inversiveDist ω s (ω ^ 2) s = 3 / (2 * s ^ 2) - 1 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine inversiveDist_of_dist_sq_three ?_ hs
  rw [exp_two_pi_div_three_sq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, exp_two_pi_div_three_re,
    exp_two_pi_div_three_im]
  linear_combination h3

/-- The point `iμ = M(∞)` lies outside both inner disks. -/
private theorem normalMu_not_mem_inner (hs0 : 0 < s) (hs1 : s < 1) :
    innerRadius (threeDiskC s) <
        ‖Complex.I * (normalMu s : ℂ) - (innerDist (threeDiskC s) : ℂ)‖ ∧
      innerRadius (threeDiskC s) <
        ‖Complex.I * (normalMu s : ℂ) + (innerDist (threeDiskC s) : ℂ)‖ := by
  obtain ⟨F1, -, -⟩ := normal_scalar_identities hs0 hs1
  have hτ := normalTau_pos hs0 hs1
  have ha := innerRadius_threeDiskC_pos hs0 hs1
  constructor
  · rw [lt_norm_iff_lt_normSq ha, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  · rw [lt_norm_iff_lt_normSq ha, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith

/-- **Normal form of the three-disk configuration** (Sec. S4, third paragraph).

Let `0 < s < √3/2`, `ω = exp(2πi/3)`, `C = 3/(2s²) - 1` (`threeDiskC s`),
`a = (C + √((C+1)(C-1/2)))⁻¹` (`innerRadius C`), `d = a √((C+1)/2)` (`innerDist C`),
`κ = √(1 - s²)`, `μ = (1 + s - κ)/(1 + s + κ)`, and let `M z = i μ (z + κ)/(z - κ)`
(`normalMap s`), a Möbius transformation with pole `κ`.  Then:

* `0 < a < d` and `d + a < 1`: the two inner disks are disjoint, do not contain the origin and
  lie inside the unit disk;
* the pole `κ` lies in the first disk `|z - 1| < s`;
* `M` maps the circle `|z - 1| = s` onto the unit circle, and the open disk `|z - 1| < s`
  (minus the pole) exactly to `{|w| > 1}`;
* `M` maps the disks `|z - ω| < s` and `|z - ω²| < s` onto the disks `|w - d| < a` and
  `|w + d| < a`: equal radii `a`, opposite centres `±d` at distance `d` from zero;
* `M` intertwines complex conjugation with the reflection `w ↦ -conj w` through the imaginary
  diameter of the unit disk, and this reflection exchanges the two inner disks. -/
theorem three_disks_normal_form {s : ℝ} (hs0 : 0 < s) (hs : s < √3 / 2) :
    (0 < innerRadius (threeDiskC s) ∧
      innerRadius (threeDiskC s) < innerDist (threeDiskC s) ∧
      innerDist (threeDiskC s) + innerRadius (threeDiskC s) < 1) ∧
    ‖(normalKappa s : ℂ) - 1‖ < s ∧
    (∀ z : ℂ, z ≠ (normalKappa s : ℂ) → (‖z - 1‖ = s ↔ ‖normalMap s z‖ = 1)) ∧
    (∀ w : ℂ, ‖w‖ = 1 →
      ∃ z : ℂ, z ≠ (normalKappa s : ℂ) ∧ ‖z - 1‖ = s ∧ normalMap s z = w) ∧
    (∀ z : ℂ, z ≠ (normalKappa s : ℂ) → (‖z - 1‖ < s ↔ 1 < ‖normalMap s z‖)) ∧
    (∀ z : ℂ, z ≠ (normalKappa s : ℂ) →
      (‖z - ω‖ < s ↔
        ‖normalMap s z - (innerDist (threeDiskC s) : ℂ)‖ < innerRadius (threeDiskC s))) ∧
    (∀ z : ℂ, z ≠ (normalKappa s : ℂ) →
      (‖z - ω ^ 2‖ < s ↔
        ‖normalMap s z + (innerDist (threeDiskC s) : ℂ)‖ < innerRadius (threeDiskC s))) ∧
    (∀ w : ℂ, ‖w - (innerDist (threeDiskC s) : ℂ)‖ < innerRadius (threeDiskC s) ∨
        ‖w + (innerDist (threeDiskC s) : ℂ)‖ < innerRadius (threeDiskC s) →
      ∃ z : ℂ, z ≠ (normalKappa s : ℂ) ∧ normalMap s z = w) ∧
    (∀ z : ℂ, normalMap s (conj z) = -conj (normalMap s z)) ∧
    (∀ w : ℂ, ‖-conj w‖ = ‖w‖ ∧
      ‖-conj w - (innerDist (threeDiskC s) : ℂ)‖ = ‖w + (innerDist (threeDiskC s) : ℂ)‖) := by
  have hs1 : s < 1 := lt_one_of_lt_sqrt_three_div_two hs
  have hC := one_lt_threeDiskC hs0 hs
  have hκ2 := normalKappa_sq hs0 hs1
  have hκ0 := normalKappa_pos hs0 hs1
  have hκ1 := normalKappa_lt_one hs0 hs1
  have hμ0 := normalMu_pos hs0 hs1
  have hμ1 := normalMu_lt_one hs0 hs1
  refine ⟨⟨innerRadius_pos (by linarith), innerRadius_lt_innerDist hC,
    innerDist_add_innerRadius_lt_one hC⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the pole lies in the first disk
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith
  · exact fun z hz => (normalMap_norm_eq_one_iff hs0 hs1 hz).symm
  · intro w hw
    have hne : w ≠ Complex.I * (normalMu s : ℂ) := by
      rintro rfl
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hμ0] at hw
      linarith
    obtain ⟨z, hz, rfl⟩ := normalMap_surj hs0 hs1 hne
    exact ⟨z, hz, (normalMap_norm_eq_one_iff hs0 hs1 hz).mp hw, rfl⟩
  · exact fun z hz => (normalMap_one_lt_norm_iff hs0 hs1 hz).symm
  · exact fun z hz => normalMap_inner_disk_iff hs0 hs1 hz
  · exact fun z hz => normalMap_inner_disk_iff' hs0 hs1 hz
  · intro w hw
    apply normalMap_surj hs0 hs1
    rintro rfl
    obtain ⟨h1, h2⟩ := normalMu_not_mem_inner hs0 hs1
    rcases hw with hw | hw <;> linarith
  · exact normalMap_conj s
  · intro w
    refine ⟨by rw [norm_neg, Complex.norm_conj], ?_⟩
    have : -conj w - (innerDist (threeDiskC s) : ℂ) =
        -conj (w + (innerDist (threeDiskC s) : ℂ)) := by
      rw [map_add, Complex.conj_ofReal]; ring
    rw [this, norm_neg, Complex.norm_conj]

/-- `M` is injective away from its pole. -/
theorem normalMap_inj (hs0 : 0 < s) (hs1 : s < 1) {z₁ z₂ : ℂ}
    (h₁ : z₁ ≠ (normalKappa s : ℂ)) (h₂ : z₂ ≠ (normalKappa s : ℂ))
    (h : normalMap s z₁ = normalMap s z₂) : z₁ = z₂ := by
  have hκ : (normalKappa s : ℂ) ≠ 0 := by
    exact_mod_cast (normalKappa_pos hs0 hs1).ne'
  have hμ : (normalMu s : ℂ) ≠ 0 := by
    exact_mod_cast (normalMu_pos hs0 hs1).ne'
  unfold normalMap at h
  rw [div_eq_div_iff (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)] at h
  have h0 : (2 * Complex.I * (normalMu s : ℂ) * (normalKappa s : ℂ)) * (z₁ - z₂) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact absurd h0
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hμ) hκ)
  · exact sub_eq_zero.mp h0

/-- The inner-disk statements of `three_disks_normal_form` without the side condition `z ≠ κ`:
at the pole `κ` (where Lean's convention `x / 0 = 0` gives `normalMap s κ = 0`) both sides of
both equivalences are false, since the pole lies in the first disk and `a < d`. -/
theorem three_disks_normal_form_inner {s : ℝ} (hs0 : 0 < s) (hs : s < √3 / 2) (z : ℂ) :
    (‖z - ω‖ < s ↔
      ‖normalMap s z - (innerDist (threeDiskC s) : ℂ)‖ < innerRadius (threeDiskC s)) ∧
    (‖z - ω ^ 2‖ < s ↔
      ‖normalMap s z + (innerDist (threeDiskC s) : ℂ)‖ < innerRadius (threeDiskC s)) := by
  have hs1 : s < 1 := lt_one_of_lt_sqrt_three_div_two hs
  by_cases hz : z = (normalKappa s : ℂ)
  · have hC := one_lt_threeDiskC hs0 hs
    have had := innerRadius_lt_innerDist hC
    have hd := innerDist_pos (by linarith : (1 : ℝ) / 2 ≤ threeDiskC s)
    have hκ2 := normalKappa_sq hs0 hs1
    have hκ0 := normalKappa_pos hs0 hs1
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hM : normalMap s z = 0 := by
      unfold normalMap
      rw [hz, sub_self, div_zero]
    have hR1 : ¬ ‖normalMap s z - (innerDist (threeDiskC s) : ℂ)‖ <
        innerRadius (threeDiskC s) := by
      rw [hM, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      exact not_lt.mpr had.le
    have hR2 : ¬ ‖normalMap s z + (innerDist (threeDiskC s) : ℂ)‖ <
        innerRadius (threeDiskC s) := by
      rw [hM, zero_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      exact not_lt.mpr had.le
    have hL1 : ¬ ‖z - ω‖ < s := by
      rw [hz, norm_lt_iff_normSq_lt hs0, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, exp_two_pi_div_three_re, exp_two_pi_div_three_im]
      nlinarith
    have hL2 : ¬ ‖z - ω ^ 2‖ < s := by
      rw [hz, exp_two_pi_div_three_sq, norm_lt_iff_normSq_lt hs0, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, exp_two_pi_div_three_re, exp_two_pi_div_three_im]
      nlinarith
    exact ⟨iff_of_false hL1 hR1, iff_of_false hL2 hR2⟩
  · exact ⟨normalMap_inner_disk_iff hs0 hs1 hz, normalMap_inner_disk_iff' hs0 hs1 hz⟩

/-- The matrix of the Möbius transformation `normalMap s`. -/
noncomputable def normalMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * (normalMu s : ℂ), Complex.I * (normalMu s : ℂ) * (normalKappa s : ℂ);
    1, -(normalKappa s : ℂ)]

/-- `normalMap s` is the Möbius transformation of `normalMatrix s`. -/
theorem mobius_normalMatrix (s : ℝ) (z : ℂ) : mobius (normalMatrix s) z = normalMap s z := by
  have e00 : normalMatrix s 0 0 = Complex.I * (normalMu s : ℂ) := rfl
  have e01 : normalMatrix s 0 1 = Complex.I * (normalMu s : ℂ) * (normalKappa s : ℂ) := rfl
  have e10 : normalMatrix s 1 0 = 1 := rfl
  have e11 : normalMatrix s 1 1 = -(normalKappa s : ℂ) := rfl
  unfold mobius normalMap
  rw [e00, e01, e10, e11]
  congr 1 <;> ring

/-- `normalMatrix s` is invertible: `normalMap s` is a genuine Möbius transformation. -/
theorem det_normalMatrix_ne_zero (hs0 : 0 < s) (hs1 : s < 1) : (normalMatrix s).det ≠ 0 := by
  have hκ : (normalKappa s : ℂ) ≠ 0 := by
    exact_mod_cast (normalKappa_pos hs0 hs1).ne'
  have hμ : (normalMu s : ℂ) ≠ 0 := by
    exact_mod_cast (normalMu_pos hs0 hs1).ne'
  have : (normalMatrix s).det = -(2 * Complex.I * (normalMu s : ℂ) * (normalKappa s : ℂ)) := by
    unfold normalMatrix
    rw [Matrix.det_fin_two_of]
    ring
  rw [this]
  exact neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hμ) hκ)

/-- The chain of equalities of Sec. S4:
`C = 3/(2s²) - 1 = (2d² - a²)/a² = (1 - d² + a²)/(2a)`, each term being an inversive distance:
of two of the original disks, of the two inner disks of the normal form, and of an inner disk
and the outer unit circle. -/
theorem three_disks_inversive_chain {s : ℝ} (hs0 : 0 < s) (hs : s < √3 / 2) :
    inversiveDist 1 s ω s = threeDiskC s ∧
    inversiveDist ω s (ω ^ 2) s = threeDiskC s ∧
    inversiveDist (innerDist (threeDiskC s) : ℂ) (innerRadius (threeDiskC s))
        (-(innerDist (threeDiskC s) : ℂ)) (innerRadius (threeDiskC s)) = threeDiskC s ∧
    inversiveDist 0 (-1) (innerDist (threeDiskC s) : ℂ) (innerRadius (threeDiskC s)) =
      threeDiskC s := by
  have hC := one_lt_threeDiskC hs0 hs
  have hC' : (1 : ℝ) / 2 ≤ threeDiskC s := by linarith
  have ha := innerRadius_pos hC'
  have hd := innerDist_pos hC'
  have hnorm : ‖(innerDist (threeDiskC s) : ℂ)‖ = innerDist (threeDiskC s) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  refine ⟨inversiveDist_one_omega hs0.ne', inversiveDist_omega_omega_sq hs0.ne', ?_, ?_⟩
  · rw [inversiveDist_opposite _ ha.ne', hnorm]
    exact inversive_inner_param hC'
  · rw [inversiveDist_unit_exterior, hnorm]
    exact inversive_outer_param hC'

/-- **The parameters of the normal form are forced by Möbius invariance** (the argument of the
paper).  Let `0 < s < √3/2` and let `M` be *any* invertible matrix whose Möbius transformation
maps the disk `|z - 1| < s` to the exterior `{|w| > 1}` of the unit circle and the disks
`|z - ω| < s`, `|z - ω²| < s` to two disks of equal radius `a` with opposite centres `±p`.  Then
`a = [C + √((C+1)(C-1/2))]⁻¹` and `|p| = a √((C+1)/2)` with `C = 3/(2s²) - 1`. -/
theorem normal_form_params_forced {s : ℝ} (hs0 : 0 < s) (hs : s < √3 / 2)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0) {p : ℂ} {a : ℝ} (ha : 0 < a)
    (h1 : ∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - 1‖ < s ↔ 1 < ‖mobius M z‖))
    (h2 : ∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - ω‖ < s ↔ ‖mobius M z - p‖ < a))
    (h3 : ∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - ω ^ 2‖ < s ↔ ‖mobius M z + p‖ < a)) :
    a = innerRadius (threeDiskC s) ∧ ‖p‖ = innerDist (threeDiskC s) := by
  have h1' : ∀ z, M 1 0 * z + M 1 1 ≠ 0 →
      (z ∈ orientedDisk 1 s ↔ mobius M z ∈ orientedDisk 0 (-1)) := by
    intro z hz
    rw [mem_orientedDisk_of_pos hs0, mem_orientedDisk_neg one_pos, sub_zero]
    exact h1 z hz
  have h2' : ∀ z, M 1 0 * z + M 1 1 ≠ 0 →
      (z ∈ orientedDisk ω s ↔ mobius M z ∈ orientedDisk p a) := by
    intro z hz
    rw [mem_orientedDisk_of_pos hs0, mem_orientedDisk_of_pos ha]
    exact h2 z hz
  have h3' : ∀ z, M 1 0 * z + M 1 1 ≠ 0 →
      (z ∈ orientedDisk (ω ^ 2) s ↔ mobius M z ∈ orientedDisk (-p) a) := by
    intro z hz
    rw [mem_orientedDisk_of_pos hs0, mem_orientedDisk_of_pos ha, sub_neg_eq_add]
    exact h3 z hz
  have e12 := inversiveDist_mobius hM hs0.ne' hs0.ne' (by norm_num) ha.ne' h1' h2'
  have e23 := inversiveDist_mobius hM hs0.ne' hs0.ne' ha.ne' ha.ne' h2' h3'
  rw [inversiveDist_unit_exterior, inversiveDist_one_omega hs0.ne'] at e12
  rw [inversiveDist_opposite p ha.ne', inversiveDist_omega_omega_sq hs0.ne'] at e23
  have hC := one_lt_threeDiskC hs0 hs
  -- the centres are distinct: `p = 0` would give inversive distance `-1`
  have hp : p ≠ 0 := by
    rintro rfl
    have hm1 : (2 * ‖(0 : ℂ)‖ ^ 2 - a ^ 2) / a ^ 2 = -1 := by
      rw [norm_zero]
      field_simp
      ring
    unfold threeDiskC at hC
    linarith
  exact inversive_params_unique hC ha (norm_pos_iff.mpr hp) e23 e12

/-- The explicit normal form satisfies the hypotheses of `normal_form_params_forced`: the
uniqueness statement is not vacuous, and the abstract argument of the paper reproduces the
explicit values. -/
theorem normalMatrix_normal_form {s : ℝ} (hs0 : 0 < s) (hs : s < √3 / 2) :
    (normalMatrix s).det ≠ 0 ∧
    (∀ z, normalMatrix s 1 0 * z + normalMatrix s 1 1 ≠ 0 →
      (‖z - 1‖ < s ↔ 1 < ‖mobius (normalMatrix s) z‖)) ∧
    (∀ z, normalMatrix s 1 0 * z + normalMatrix s 1 1 ≠ 0 →
      (‖z - ω‖ < s ↔
        ‖mobius (normalMatrix s) z - (innerDist (threeDiskC s) : ℂ)‖ <
          innerRadius (threeDiskC s))) ∧
    (∀ z, normalMatrix s 1 0 * z + normalMatrix s 1 1 ≠ 0 →
      (‖z - ω ^ 2‖ < s ↔
        ‖mobius (normalMatrix s) z + (innerDist (threeDiskC s) : ℂ)‖ <
          innerRadius (threeDiskC s))) := by
  have hs1 : s < 1 := lt_one_of_lt_sqrt_three_div_two hs
  have hpole : ∀ z : ℂ, normalMatrix s 1 0 * z + normalMatrix s 1 1 ≠ 0 →
      z ≠ (normalKappa s : ℂ) := by
    intro z hz hzk
    apply hz
    have e10 : normalMatrix s 1 0 = 1 := rfl
    have e11 : normalMatrix s 1 1 = -(normalKappa s : ℂ) := rfl
    rw [e10, e11, hzk]
    ring
  refine ⟨det_normalMatrix_ne_zero hs0 hs1, ?_, ?_, ?_⟩
  · intro z hz
    rw [mobius_normalMatrix]
    exact (normalMap_one_lt_norm_iff hs0 hs1 (hpole z hz)).symm
  · intro z hz
    rw [mobius_normalMatrix]
    exact normalMap_inner_disk_iff hs0 hs1 (hpole z hz)
  · intro z hz
    rw [mobius_normalMatrix]
    exact normalMap_inner_disk_iff' hs0 hs1 (hpole z hz)

/-- **Existence of the normal form** (Sec. S4, third paragraph), in existential form: for
`0 < s < √3/2` there are a Möbius transformation `M` (given by an invertible matrix) and a point
`p` with `|p| = d` such that `M` maps the circle `|z - 1| = s` to the unit circle and the disk
`|z - 1| < s` to `{|w| > 1}`, maps the disks `|z - ω| < s`, `|z - ω²| < s` to the disks
`|w - p| < a`, `|w + p| < a`, and intertwines `z ↦ conj z` with the reflection `w ↦ -conj w`,
which exchanges the two inner disks.  Here `a = innerRadius C`, `d = innerDist C`,
`C = threeDiskC s`. -/
theorem exists_three_disks_normal_form {s : ℝ} (hs0 : 0 < s) (hs : s < √3 / 2) :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ), M.det ≠ 0 ∧
      ‖p‖ = innerDist (threeDiskC s) ∧
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - 1‖ = s ↔ ‖mobius M z‖ = 1)) ∧
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - 1‖ < s ↔ 1 < ‖mobius M z‖)) ∧
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 →
        (‖z - ω‖ < s ↔ ‖mobius M z - p‖ < innerRadius (threeDiskC s))) ∧
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 →
        (‖z - ω ^ 2‖ < s ↔ ‖mobius M z + p‖ < innerRadius (threeDiskC s))) ∧
      (∀ z, mobius M (conj z) = -conj (mobius M z)) ∧
      (∀ w : ℂ, ‖-conj w‖ = ‖w‖ ∧ ‖-conj w - p‖ = ‖w + p‖) := by
  have hs1 : s < 1 := lt_one_of_lt_sqrt_three_div_two hs
  have hd := innerDist_pos (by linarith [one_lt_threeDiskC hs0 hs] : (1 : ℝ) / 2 ≤ threeDiskC s)
  obtain ⟨hdet, hout, hin1, hin2⟩ := normalMatrix_normal_form hs0 hs
  obtain ⟨-, -, hcirc, -, -, -, -, -, hconj, hrefl⟩ := three_disks_normal_form hs0 hs
  have hpole : ∀ z : ℂ, normalMatrix s 1 0 * z + normalMatrix s 1 1 ≠ 0 →
      z ≠ (normalKappa s : ℂ) := by
    intro z hz hzk
    apply hz
    have e10 : normalMatrix s 1 0 = 1 := rfl
    have e11 : normalMatrix s 1 1 = -(normalKappa s : ℂ) := rfl
    rw [e10, e11, hzk]
    ring
  refine ⟨normalMatrix s, (innerDist (threeDiskC s) : ℂ), hdet, ?_, ?_, hout, hin1, hin2, ?_,
    hrefl⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  · intro z hz
    rw [mobius_normalMatrix]
    exact hcirc z (hpole z hz)
  · intro z
    rw [mobius_normalMatrix, mobius_normalMatrix]
    exact hconj z

end map

end ImpurityBound.Geometry

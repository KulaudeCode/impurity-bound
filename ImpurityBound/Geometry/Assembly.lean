import Mathlib
import ImpurityBound.Geometry.Caps
import ImpurityBound.Geometry.Constants
import ImpurityBound.Geometry.Mobius

/-!
# The replica geometry at the symmetric cross ratio: assembly  (module W9)

This file ties together the three geometry modules formalizing **Sec. S4** ("The replica geometry
at the symmetric cross ratio", pages 7–8) of the paper
*Bulk Entanglement Bounds Quantum Impurity Entropy from Below*:

* `ImpurityBound.Geometry.Caps` (first paragraph of Sec. S4): the three round disks of radius
  `s_* = sin(π/12)` (`sStar`) inscribed in the caps of the replica surface;
* `ImpurityBound.Geometry.Mobius` (third paragraph, generic parameters): disk automorphisms,
  inversive distance, and the normal form of three disks of radius `s` centred at the cube roots
  of unity;
* `ImpurityBound.Geometry.Constants` (third paragraph and Eqs. (S3), (S4), numerics): the numbers
  `C = 11 + 6√3` (`Cinv`), `a` (`aStar`), `d` (`dStar`), `q = e^{π/3}` (`qStar`), `ℓ` (`ellStar`)
  and `λ` (`lamStar`), *defined* by explicit formulas.

The physical hypotheses of the development (`ImpurityBound.BulkCFT.P_vac`,
`ImpurityBound.BoundaryFlow.mobius` in `Core/Setup.lean`) mention only the two real numbers
`ellStar` and `lamStar`.  The purpose of this file is to certify that these numbers are exactly
the geometric quantities of Sec. S4, i.e. that the chain

`caps  →  s_*  →  C  →  (a, d)  →  q  →  (ℓ, λ)`

of the paper holds for the constants of `Constants.lean`.  Sentence by sentence:

* "After rescaling the centers to the cube roots of unity, the common radius is
  `s_* = 2b/(1 + b²) = sin(π/12)`" and "`C = 3/(2s_*²) - 1`":
  `Cinv_eq_sStar`, `threeDiskC_sStar`, `innerRadius_sStar`, `innerDist_sStar` (the generic
  parameters of `Mobius.lean` at `s = sStar` are the constants of `Constants.lean`), and the
  closed forms `normalKappa_sStar` (`κ = cos(π/12)`), `normalMu_sStar` (`μ = tan(π/24) = b`),
  `normalMap_sStar_apply` of the explicit Möbius transformation `M z = i μ (z + κ)/(z - κ)`.
* "Use the reflection-invariant circle as the outer unit circle and place the origin at the
  hyperbolic midpoint of the two inner disk centers.  Their Euclidean centers are then opposite,
  at distance `d` from zero, and their radii are equal to `a`":
  `three_disks_normal_form_sStar` (explicit `M = normalMap sStar`),
  `normalMap_sStar_pants` (the complement of the three closed disks is mapped to the unit disk
  minus the two closed inner disks: the unit circle is "seen from inside"),
  `exists_three_disks_normal_form_sStar` (existential form), and
  `normal_form_params_forced_sStar` (*any* Möbius transformation bringing the three disks of
  radius `s_*` to such a normal form has `a = aStar` and `|p| = dStar`), and
  `inner_disks_hyperbolic_centers` (in the normal form the origin is the hyperbolic midpoint of
  the two inner disks: they are hyperbolic disks of equal radius about opposite points `±h`).
* "Every pair of circles has the same inversive distance `C`, which can be evaluated in either
  set of coordinates, `C = 3/(2s_*²) - 1 = (2d² - a²)/a² = (1 - d² + a²)/(2a)`":
  `inversive_chain_sStar`, `inversiveDist_normal_form_star`.
* "To extract a concentric annulus of logarithmic width `π/3`, rescale the remaining outer circle
  to unit radius.  The inner disk now has center of modulus `qd` and radius `qa`, where
  `q = e^{π/3}` and `q(d+a) < 1`": `inner_disk_subset_ball` (the inner disks lie inside the
  circle of radius `e^{-π/3}`), `rescaled_disk_iff`, `norm_qStar_mul`,
  `rescaled_disk_subset_unit_ball`.
* "Writing it as the image of a disk of radius `e^{-ℓ}` under a disk automorphism gives" Eq. (S3),
  `cosh ℓ = (1 - q²d² + q²a²)/(2qa)`, `λ sinh ℓ = (1 + q²d² - q²a²)/(2qa)`, with
  `λ = (1 + |z₀|²)/(1 - |z₀|²)` the factor of Eq. (S2):
  - generic statements, complementing M10(a): `diskAut_image_forces_S3` (if `diskAut z₀` maps the
    centred disk of radius `e^{-ℓ}` onto the disk of centre `c` and radius `A`, then Eq. (S3)
    holds with `|c|`, `A` in place of `qd`, `qa`), `exists_diskAut_image_center` (existence for a
    complex centre), `pos_of_diskAut_image_subset`, `disk_eq_disk`, `diskAut_injOn`,
    `exists_diskAut_eq`, `diskAut_image_annulus`, `diskAut_neg_neg`, `diskAut_neg_image`;
  - for the constants: `rescaled_disk_is_diskAut_image` (the rescaled inner disk *is* the image
    of the centred disk of radius `e^{-ellStar}` under a disk automorphism with
    `(1 + |z₀|²)/(1 - |z₀|²) = lamStar`), `diskAut_params_star` (the same with a real parameter
    `z₀ = k` and the explicit centre/radius equations of M10(a)), and `ellStar_lamStar_forced`
    (conversely, *every* such representation has `ℓ = ellStar` and `λ = lamStar`);
    `norm_sq_diskAut_param` gives `|z₀|² = (λ - 1)/(λ + 1)`.
* "With suitable disk coordinates the transfer operator of the vacuum-filled annulus factors as
  `e^{-πD/3} U e^{-ℓD}`, where `U` implements the disk automorphism for the remaining hole"
  (geometric content only): `unit_disk_minus_inner_disk` and `vacuum_annulus_decomposition`, the
  region between the unit circle and the remaining inner disk is the union of the annulus
  `e^{-π/3} ≤ |w| < 1` and the `q⁻¹`-rescaled image under the disk automorphism of the annulus
  `e^{-ellStar} ≤ |z| < 1`.

The main theorem `geometry_summary` bundles these facts.

Everything is proved unconditionally from the three imported modules; no statement of the paper
is weakened.  What is *not* proved here (and is part of the physical input P4/P6 of the
blueprint, see `Core/Setup.lean`) is the conformal-field-theory content of the second paragraph
of Sec. S4 (circular uniformization, monotonicity of the Dirichlet energy, contraction
`(s_*/s)^D`) and the operator statement that the transfer operator of the vacuum-filled annulus
is `e^{-πD/3} U e^{-ℓD}`; this file only certifies the planar geometry on which they rest.
-/

open scoped ComplexConjugate Real

namespace ImpurityBound.Geometry

/-- The primitive cube root of unity `ω = e^{2πi/3}` (same expression as in
`ImpurityBound.Geometry.Caps` and `ImpurityBound.Geometry.Mobius`). -/
local notation "ω" => Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

/-! ### The radius `s_*` and the inversive distance `C` -/

/-- "`C = 3/(2s_*²) - 1`" (Sec. S4): the constant `Cinv = 11 + 6√3` of `Constants.lean` is the
inversive distance of two of the three round disks of radius `s_* = sStar` of `Caps.lean`. -/
theorem Cinv_eq_sStar : Cinv = 3 / (2 * sStar ^ 2) - 1 := by
  rw [sStar_eq_sin, Cinv_eq_sin]

/-- The generic inversive distance `threeDiskC s = 3/(2s²) - 1` of `Mobius.lean`, evaluated at
`s = s_*`, is `Cinv`. -/
theorem threeDiskC_sStar : threeDiskC sStar = Cinv :=
  Cinv_eq_sStar.symm

/-- The generic inner radius `[C + √((C+1)(C-1/2))]⁻¹` of `Mobius.lean` at `C = Cinv` is the
constant `aStar` of `Constants.lean`. -/
theorem innerRadius_Cinv : innerRadius Cinv = aStar := rfl

/-- The generic centre distance `a √((C+1)/2)` of `Mobius.lean` at `C = Cinv` is the constant
`dStar` of `Constants.lean`. -/
theorem innerDist_Cinv : innerDist Cinv = dStar := rfl

/-- The inner radius of the normal form of the three disks of radius `s_*` is `aStar`. -/
theorem innerRadius_sStar : innerRadius (threeDiskC sStar) = aStar := by
  rw [threeDiskC_sStar, innerRadius_Cinv]

/-- The centre distance of the normal form of the three disks of radius `s_*` is `dStar`. -/
theorem innerDist_sStar : innerDist (threeDiskC sStar) = dStar := by
  rw [threeDiskC_sStar, innerDist_Cinv]

/-- `s_* < 1`. -/
theorem sStar_lt_one : sStar < 1 := by
  have h1 := sStar_sq
  have h2 := sStar_pos
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  nlinarith

/-- The pole `κ = √(1 - s_*²)` of the normalising Möbius transformation is `cos(π/12)`. -/
theorem normalKappa_sStar : normalKappa sStar = Real.cos (π / 12) := by
  have hpi := Real.pi_pos
  rw [normalKappa, sStar_eq_sin,
    ← Real.cos_eq_sqrt_one_sub_sin_sq (by linarith) (by linarith)]

/-- The normalisation `μ = (1 + s_* - κ)/(1 + s_* + κ)` of the normalising Möbius transformation
is `tan(π/24)`, the radius `b` of the disk in the `y`-coordinate of Sec. S4 (`bStar`). -/
theorem normalMu_sStar : normalMu sStar = Real.tan (π / 24) := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos (π / 24) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [normalMu_eq sStar_pos sStar_lt_one, normalKappa_sStar, sStar_eq_sin,
    show π / 12 = 2 * (π / 24) by ring, Real.sin_two_mul, Real.cos_two_mul,
    Real.tan_eq_sin_div_cos]
  field_simp
  ring

/-- The normalising Möbius transformation at `s = s_*`, explicitly:
`M z = i tan(π/24) (z + cos(π/12))/(z - cos(π/12))`. -/
theorem normalMap_sStar_apply (z : ℂ) :
    normalMap sStar z =
      Complex.I * (Real.tan (π / 24) : ℂ) * (z + (Real.cos (π / 12) : ℂ)) /
        (z - (Real.cos (π / 12) : ℂ)) := by
  rw [normalMap, normalMu_sStar, normalKappa_sStar]

/-! ### The normal form of the three disks of radius `s_*` -/

/-- **Normal form of the three round disks of radius `s_*`** (Sec. S4, third paragraph; M10(c) at
`s = sStar`).  Let `ω = exp(2πi/3)`, `κ = √(1 - s_*²) = cos(π/12)`,
`μ = (1 + s_* - κ)/(1 + s_* + κ) = tan(π/24)` and `M z = i μ (z + κ)/(z - κ)`
(`normalMap sStar`), a Möbius transformation with pole `κ`.  Then, with the constants
`a = aStar`, `d = dStar` of `Constants.lean`:

* `0 < a < d` and `d + a < 1`;
* the pole `κ` lies in the first disk `|z - 1| < s_*`;
* `M` maps the circle `|z - 1| = s_*` onto the unit circle and the open disk `|z - 1| < s_*`
  (minus the pole) exactly to `{|w| > 1}`;
* `M` maps the disks `|z - ω| < s_*` and `|z - ω²| < s_*` onto the disks `|w - d| < a` and
  `|w + d| < a`: equal radii `a`, opposite centres `±d` at distance `d` from zero;
* `M` intertwines complex conjugation with the reflection `w ↦ -conj w` through the imaginary
  diameter of the unit disk, and this reflection exchanges the two inner disks. -/
theorem three_disks_normal_form_sStar :
    (0 < aStar ∧ aStar < dStar ∧ dStar + aStar < 1) ∧
    ‖(normalKappa sStar : ℂ) - 1‖ < sStar ∧
    (∀ z : ℂ, z ≠ (normalKappa sStar : ℂ) → (‖z - 1‖ = sStar ↔ ‖normalMap sStar z‖ = 1)) ∧
    (∀ w : ℂ, ‖w‖ = 1 →
      ∃ z : ℂ, z ≠ (normalKappa sStar : ℂ) ∧ ‖z - 1‖ = sStar ∧ normalMap sStar z = w) ∧
    (∀ z : ℂ, z ≠ (normalKappa sStar : ℂ) → (‖z - 1‖ < sStar ↔ 1 < ‖normalMap sStar z‖)) ∧
    (∀ z : ℂ, z ≠ (normalKappa sStar : ℂ) →
      (‖z - ω‖ < sStar ↔ ‖normalMap sStar z - (dStar : ℂ)‖ < aStar)) ∧
    (∀ z : ℂ, z ≠ (normalKappa sStar : ℂ) →
      (‖z - ω ^ 2‖ < sStar ↔ ‖normalMap sStar z + (dStar : ℂ)‖ < aStar)) ∧
    (∀ w : ℂ, ‖w - (dStar : ℂ)‖ < aStar ∨ ‖w + (dStar : ℂ)‖ < aStar →
      ∃ z : ℂ, z ≠ (normalKappa sStar : ℂ) ∧ normalMap sStar z = w) ∧
    (∀ z : ℂ, normalMap sStar (conj z) = -conj (normalMap sStar z)) ∧
    (∀ w : ℂ, ‖-conj w‖ = ‖w‖ ∧ ‖-conj w - (dStar : ℂ)‖ = ‖w + (dStar : ℂ)‖) := by
  have h := three_disks_normal_form sStar_pos sStar_lt
  rw [innerRadius_sStar, innerDist_sStar] at h
  exact h

private theorem gt_iff_of_lt_iff_of_eq_iff {a b c d : ℝ} (h1 : a < b ↔ c < d)
    (h2 : a = b ↔ c = d) : b < a ↔ d < c := by
  rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, h1, h2]

/-- The unit circle is "seen from inside": `M = normalMap sStar` maps the complement of the three
closed disks of radius `s_*` (the pair of pants) exactly to the open unit disk minus the two
closed inner disks of radius `a` centred at `±d`. -/
theorem normalMap_sStar_pants {z : ℂ} (hz : z ≠ (normalKappa sStar : ℂ)) :
    (sStar < ‖z - 1‖ ∧ sStar < ‖z - ω‖ ∧ sStar < ‖z - ω ^ 2‖) ↔
      (‖normalMap sStar z‖ < 1 ∧ aStar < ‖normalMap sStar z - (dStar : ℂ)‖ ∧
        aStar < ‖normalMap sStar z + (dStar : ℂ)‖) := by
  have h0 := sStar_pos
  have h1 := sStar_lt_one
  have e1 := normalMap_norm_lt_one_iff h0 h1 hz
  have e2 := gt_iff_of_lt_iff_of_eq_iff (normalMap_inner_disk_iff h0 h1 hz)
    (normalMap_inner_circle_iff h0 h1 hz)
  have e3 := gt_iff_of_lt_iff_of_eq_iff (normalMap_inner_disk_iff' h0 h1 hz)
    (normalMap_inner_circle_iff' h0 h1 hz)
  rw [innerRadius_sStar, innerDist_sStar] at e2 e3
  rw [e1, e2, e3]

/-- **Existence of the normal form at `s = s_*`**, existential form: there are a Möbius
transformation `M` (given by an invertible matrix) and a point `p` with `|p| = dStar` such that
`M` maps the circle `|z - 1| = s_*` to the unit circle and the disk `|z - 1| < s_*` to
`{|w| > 1}`, maps the disks `|z - ω| < s_*`, `|z - ω²| < s_*` to the disks `|w - p| < aStar`,
`|w + p| < aStar`, and intertwines `z ↦ conj z` with the reflection `w ↦ -conj w`, which
exchanges the two inner disks. -/
theorem exists_three_disks_normal_form_sStar :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ), M.det ≠ 0 ∧ ‖p‖ = dStar ∧
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - 1‖ = sStar ↔ ‖mobius M z‖ = 1)) ∧
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - 1‖ < sStar ↔ 1 < ‖mobius M z‖)) ∧
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - ω‖ < sStar ↔ ‖mobius M z - p‖ < aStar)) ∧
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - ω ^ 2‖ < sStar ↔ ‖mobius M z + p‖ < aStar)) ∧
      (∀ z, mobius M (conj z) = -conj (mobius M z)) ∧
      (∀ w : ℂ, ‖-conj w‖ = ‖w‖ ∧ ‖-conj w - p‖ = ‖w + p‖) := by
  have h := exists_three_disks_normal_form sStar_pos sStar_lt
  rw [innerRadius_sStar, innerDist_sStar] at h
  exact h

/-- **The constants `a`, `d` are forced by the geometry.**  Let `M` be *any* invertible matrix
whose Möbius transformation maps the disk `|z - 1| < s_*` to the exterior `{|w| > 1}` of the unit
circle and the disks `|z - ω| < s_*`, `|z - ω²| < s_*` to two disks of equal radius `a` with
opposite centres `±p`.  Then `a = aStar` and `|p| = dStar` (by Möbius invariance of the inversive
distance, as in the paper). -/
theorem normal_form_params_forced_sStar {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0)
    {p : ℂ} {a : ℝ} (ha : 0 < a)
    (h1 : ∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - 1‖ < sStar ↔ 1 < ‖mobius M z‖))
    (h2 : ∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - ω‖ < sStar ↔ ‖mobius M z - p‖ < a))
    (h3 : ∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - ω ^ 2‖ < sStar ↔ ‖mobius M z + p‖ < a)) :
    a = aStar ∧ ‖p‖ = dStar := by
  have h := normal_form_params_forced sStar_pos sStar_lt hM ha h1 h2 h3
  rwa [innerRadius_sStar, innerDist_sStar] at h

/-- "Every pair of circles has the same inversive distance `C`" (Sec. S4), in the original
coordinates: the three circles of radius `s_*` centred at the cube roots of unity have pairwise
inversive distance `Cinv`. -/
theorem inversive_chain_sStar :
    inversiveDist 1 sStar ω sStar = Cinv ∧
    inversiveDist 1 sStar (ω ^ 2) sStar = Cinv ∧
    inversiveDist ω sStar (ω ^ 2) sStar = Cinv := by
  have hs := sStar_pos.ne'
  rw [Cinv_eq_sStar]
  exact ⟨inversiveDist_one_omega hs, inversiveDist_one_omega_sq hs,
    inversiveDist_omega_omega_sq hs⟩

/-- "Every pair of circles has the same inversive distance `C`" (Sec. S4), in the normal form:
two circles of radius `aStar` with opposite centres `±p`, `|p| = dStar`, and the unit circle
(oriented as the boundary of `{|w| > 1}`, i.e. with signed radius `-1`) have pairwise inversive
distance `Cinv`; these are the expressions `(2d² - a²)/a²` and `(1 - d² + a²)/(2a)`. -/
theorem inversiveDist_normal_form_star {p : ℂ} (hp : ‖p‖ = dStar) :
    inversiveDist p aStar (-p) aStar = Cinv ∧
    inversiveDist 0 (-1) p aStar = Cinv ∧
    inversiveDist 0 (-1) (-p) aStar = Cinv := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inversiveDist_opposite p aStar_pos.ne', hp, inversive_inner]
  · rw [inversiveDist_unit_exterior, hp, inversive_outer]
  · rw [inversiveDist_unit_exterior, norm_neg, hp, inversive_outer]

/-! ### Generic complements on disk automorphisms: Eq. (S3) is forced -/

/-- Every complex number is its modulus times a unit vector. -/
theorem exists_unit_mul (c : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ c = (‖c‖ : ℂ) * u := by
  by_cases h0 : c = 0
  · exact ⟨1, norm_one, by simp [h0]⟩
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr h0
    have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    refine ⟨c / (‖c‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self hpos.ne']
    · field_simp

/-- If the open disk of centre `c` and radius `r > 0` is contained in the open disk of centre `c'`
and radius `r'`, then `|c - c'| + r ≤ r'`. -/
theorem disk_subset_disk {c c' : ℂ} {r r' : ℝ} (hr : 0 < r)
    (h : ∀ w : ℂ, ‖w - c‖ < r → ‖w - c'‖ < r') : ‖c - c'‖ + r ≤ r' := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨u, hu, hcu⟩ := exists_unit_mul (c - c')
  set t : ℝ := max (r' - ‖c - c'‖) 0 with ht
  have ht0 : 0 ≤ t := le_max_right _ _
  have htr : t < r := max_lt (by linarith) hr
  have htd : r' ≤ ‖c - c'‖ + t := by
    have := le_max_left (r' - ‖c - c'‖) 0
    linarith
  have h1 : ‖(c + (t : ℂ) * u) - c‖ < r := by
    rw [add_sub_cancel_left, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact htr
  have h2 := h _ h1
  have e : (c + (t : ℂ) * u) - c' = ((‖c - c'‖ + t : ℝ) : ℂ) * u := by
    push_cast
    linear_combination hcu
  rw [e, norm_mul, hu, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) ht0)] at h2
  linarith

/-- Two open disks with positive radii that coincide as sets have the same centre and the same
radius. -/
theorem disk_eq_disk {c c' : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : ∀ w : ℂ, ‖w - c‖ < r ↔ ‖w - c'‖ < r') : c = c' ∧ r = r' := by
  have h1 := disk_subset_disk hr (fun w => (h w).mp)
  have h2 := disk_subset_disk hr' (fun w => (h w).mpr)
  rw [norm_sub_rev] at h2
  have h0 : ‖c - c'‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp h0), by linarith⟩

/-- The algebra behind Eq. (S3): for the centre modulus `Dc = k(1-ρ²)/(1-k²ρ²)` and the radius
`A = ρ(1-k²)/(1-k²ρ²)` of the image of the centred disk of radius `ρ` under a disk automorphism
with `|z₀| = k` (see `diskAut_image_disk`),
`(1 - Dc² + A²)/(2A) = (ρ⁻¹ + ρ)/2` and `(1 + Dc² - A²)/(2A) = (1+k²)/(1-k²) · (ρ⁻¹ - ρ)/2`. -/
theorem diskAut_disk_identities {k ρ : ℝ} (hk : k ^ 2 < 1) (hρ0 : 0 < ρ) (hρ : ρ ^ 2 < 1) :
    (1 - (k * (1 - ρ ^ 2) / (1 - k ^ 2 * ρ ^ 2)) ^ 2 +
          (ρ * (1 - k ^ 2) / (1 - k ^ 2 * ρ ^ 2)) ^ 2) /
        (2 * (ρ * (1 - k ^ 2) / (1 - k ^ 2 * ρ ^ 2))) = (ρ⁻¹ + ρ) / 2 ∧
    (1 + (k * (1 - ρ ^ 2) / (1 - k ^ 2 * ρ ^ 2)) ^ 2 -
          (ρ * (1 - k ^ 2) / (1 - k ^ 2 * ρ ^ 2)) ^ 2) /
        (2 * (ρ * (1 - k ^ 2) / (1 - k ^ 2 * ρ ^ 2))) =
      (1 + k ^ 2) / (1 - k ^ 2) * ((ρ⁻¹ - ρ) / 2) := by
  have h1 : 1 - k ^ 2 ≠ 0 := by linarith
  have hN : 1 - k ^ 2 * ρ ^ 2 ≠ 0 := by nlinarith [sq_nonneg k, sq_nonneg ρ]
  have hρ' : ρ ≠ 0 := hρ0.ne'
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **Eq. (S3) is forced.**  "Writing it as the image of a disk of radius `e^{-ℓ}` under a disk
automorphism gives" Eq. (S3): if the disk automorphism `diskAut z₀` (`|z₀| < 1`) maps the centred
disk of radius `e^{-ℓ}` (`ℓ > 0`) onto the round disk of centre `c` and radius `A`, then
`cosh ℓ = (1 - |c|² + A²)/(2A)` and `λ sinh ℓ = (1 + |c|² - A²)/(2A)` with
`λ = (1 + |z₀|²)/(1 - |z₀|²)` the factor of Eq. (S2).  (This is the converse of
`exists_diskAut_params`: there `z₀` and `ℓ` are constructed, here they are arbitrary.) -/
theorem diskAut_image_forces_S3 {z₀ : ℂ} (hz : ‖z₀‖ < 1) {ℓ : ℝ} (hℓ : 0 < ℓ) {c : ℂ} {A : ℝ}
    (hA : 0 < A)
    (himg : ∀ w : ℂ, (∃ z, ‖z‖ < Real.exp (-ℓ) ∧ diskAut z₀ z = w) ↔ ‖w - c‖ < A) :
    Real.cosh ℓ = (1 - ‖c‖ ^ 2 + A ^ 2) / (2 * A) ∧
      (1 + ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) * Real.sinh ℓ = (1 + ‖c‖ ^ 2 - A ^ 2) / (2 * A) := by
  have hρ0 : 0 < Real.exp (-ℓ) := Real.exp_pos _
  have hρ1 : Real.exp (-ℓ) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hinv : Real.exp ℓ = (Real.exp (-ℓ))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [Real.cosh_eq, Real.sinh_eq, hinv]
  generalize Real.exp (-ℓ) = ρ at hρ0 hρ1 himg ⊢
  have hk0 : 0 ≤ ‖z₀‖ := norm_nonneg _
  have hk2 : ‖z₀‖ ^ 2 < 1 := by nlinarith
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hN : 0 < 1 - ‖z₀‖ ^ 2 * ρ ^ 2 := by nlinarith [sq_nonneg ‖z₀‖, sq_nonneg ρ]
  have hR : 0 < ρ * (1 - ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2 * ρ ^ 2) :=
    div_pos (mul_pos hρ0 (by linarith)) hN
  obtain ⟨hc, hAeq⟩ := disk_eq_disk hR hA
    (fun w => (diskAut_image_disk hz hρ0 hρ1 w).symm.trans (himg w))
  have hcn : ‖c‖ = ‖z₀‖ * (1 - ρ ^ 2) / (1 - ‖z₀‖ ^ 2 * ρ ^ 2) := by
    rw [← hc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith) hN.le), mul_div_assoc]
  obtain ⟨e1, e2⟩ := diskAut_disk_identities hk2 hρ0 hρ2
  rw [hcn, ← hAeq]
  exact ⟨e1.symm, e2.symm⟩

/-- A centred disk of radius `e^{-ℓ}` whose image under a disk automorphism is contained in a
round disk of radius `A < 1` has `ℓ > 0` (otherwise the image would contain the whole unit
disk). -/
theorem pos_of_diskAut_image_subset {z₀ : ℂ} (hz : ‖z₀‖ < 1) {ℓ : ℝ} {c : ℂ} {A : ℝ}
    (hA : A < 1)
    (himg : ∀ w : ℂ, (∃ z, ‖z‖ < Real.exp (-ℓ) ∧ diskAut z₀ z = w) → ‖w - c‖ < A) :
    0 < ℓ := by
  by_contra hcon
  rw [not_lt] at hcon
  have hρ : 1 ≤ Real.exp (-ℓ) := Real.one_le_exp (by linarith)
  have hz' : ‖-z₀‖ < 1 := by rwa [norm_neg]
  -- every point of the unit disk is in the image
  have hsurj : ∀ w : ℂ, ‖w‖ < 1 → ‖w - c‖ < A := by
    intro w hw
    refine himg w ⟨diskAut (-z₀) w, (norm_diskAut_lt_one hz' hw).trans_le hρ, ?_⟩
    have := diskAut_neg_diskAut hz' hw
    rwa [neg_neg] at this
  have h0 : ‖(0 : ℂ) - c‖ < A := hsurj 0 (by simp)
  have hA0 : 0 < A := lt_of_le_of_lt (norm_nonneg _) h0
  set r : ℝ := (1 + A) / 2 with hr
  have hr1 : r < 1 := by rw [hr]; linarith
  have hrA : A < r := by rw [hr]; linarith
  have hr0 : 0 < r := by linarith
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have h1 := hsurj (r : ℂ) (by rw [hn]; exact hr1)
  have h2 := hsurj (-(r : ℂ)) (by rw [norm_neg, hn]; exact hr1)
  have h3 : ‖(r : ℂ) - -(r : ℂ)‖ ≤ ‖(r : ℂ) - c‖ + ‖-(r : ℂ) - c‖ := by
    have := norm_sub_le ((r : ℂ) - c) (-(r : ℂ) - c)
    rwa [show (r : ℂ) - c - (-(r : ℂ) - c) = (r : ℂ) - -(r : ℂ) by ring] at this
  have h4 : ‖(r : ℂ) - -(r : ℂ)‖ = 2 * r := by
    rw [show (r : ℂ) - -(r : ℂ) = ((2 * r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  linarith

/-- Eq. (S3), existence for an arbitrary (complex) centre: every round disk of centre `c` and
radius `A > 0` inside the unit disk (`|c| + A < 1`) is the image of a centred disk of radius
`e^{-ℓ}`, `ℓ > 0`, under a disk automorphism `diskAut z₀`, `|z₀| < 1`.  (By
`diskAut_image_forces_S3`, `ℓ` and `|z₀|` then satisfy Eq. (S3).) -/
theorem exists_diskAut_image_center {A : ℝ} {c : ℂ} (hA : 0 < A) (h : ‖c‖ + A < 1) :
    ∃ (z₀ : ℂ) (ℓ : ℝ), ‖z₀‖ < 1 ∧ 0 < ℓ ∧
      ∀ w : ℂ, (∃ z, ‖z‖ < Real.exp (-ℓ) ∧ diskAut z₀ z = w) ↔ ‖w - c‖ < A := by
  obtain ⟨k, ℓ, hk0, hk1, hℓ, hDc, hAeq, -, -⟩ := exists_diskAut_params hA (norm_nonneg c) h
  obtain ⟨u, hu, hcu⟩ := exists_unit_mul c
  have hnorm : ‖(k : ℂ) * u‖ = k := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hk0]
  have hρ0 : 0 < Real.exp (-ℓ) := Real.exp_pos _
  have hρ1 : Real.exp (-ℓ) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  refine ⟨(k : ℂ) * u, ℓ, by rw [hnorm]; exact hk1, hℓ, fun w => ?_⟩
  have himg := diskAut_image_disk (z₀ := (k : ℂ) * u) (by rw [hnorm]; exact hk1) hρ0 hρ1 w
  rw [hnorm, hAeq] at himg
  have hcen : (k : ℂ) * u *
      (((1 - Real.exp (-ℓ) ^ 2) / (1 - k ^ 2 * Real.exp (-ℓ) ^ 2) : ℝ) : ℂ) = c := by
    have : ((‖c‖ : ℝ) : ℂ) = ((k * (1 - Real.exp (-ℓ) ^ 2) /
        (1 - k ^ 2 * Real.exp (-ℓ) ^ 2) : ℝ) : ℂ) := by rw [hDc]
    rw [hcu]
    conv_rhs => rw [this]
    push_cast
    ring
  rw [hcen] at himg
  exact himg

/-- A disk automorphism is injective on the unit disk. -/
theorem diskAut_injOn {z₀ z₁ z₂ : ℂ} (hz₀ : ‖z₀‖ < 1) (h₁ : ‖z₁‖ < 1) (h₂ : ‖z₂‖ < 1)
    (h : diskAut z₀ z₁ = diskAut z₀ z₂) : z₁ = z₂ := by
  rw [← diskAut_neg_diskAut hz₀ h₁, ← diskAut_neg_diskAut hz₀ h₂, h]

/-- A disk automorphism maps the unit disk onto the unit disk. -/
theorem exists_diskAut_eq {z₀ w : ℂ} (hz₀ : ‖z₀‖ < 1) (hw : ‖w‖ < 1) :
    ∃ z, ‖z‖ < 1 ∧ diskAut z₀ z = w := by
  have hz' : ‖-z₀‖ < 1 := by rwa [norm_neg]
  refine ⟨diskAut (-z₀) w, norm_diskAut_lt_one hz' hw, ?_⟩
  have := diskAut_neg_diskAut hz' hw
  rwa [neg_neg] at this

/-- If the disk automorphism `diskAut z₀` maps the centred disk of radius `ρ ≤ 1` onto the round
disk of centre `c` and radius `A`, then it maps the annulus `ρ ≤ |z| < 1` onto the unit disk
minus that round disk. -/
theorem diskAut_image_annulus {z₀ : ℂ} (hz : ‖z₀‖ < 1) {ρ : ℝ} (hρ : ρ ≤ 1) {c : ℂ} {A : ℝ}
    (himg : ∀ w : ℂ, (∃ z, ‖z‖ < ρ ∧ diskAut z₀ z = w) ↔ ‖w - c‖ < A) (w : ℂ) :
    (∃ z, ρ ≤ ‖z‖ ∧ ‖z‖ < 1 ∧ diskAut z₀ z = w) ↔ (‖w‖ < 1 ∧ A ≤ ‖w - c‖) := by
  constructor
  · rintro ⟨z, hz1, hz2, rfl⟩
    refine ⟨norm_diskAut_lt_one hz hz2, ?_⟩
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨z', hz', he⟩ := (himg _).mpr hcon
    have hzz : z' = z := diskAut_injOn hz (hz'.trans_le hρ) hz2 he
    rw [hzz] at hz'
    linarith
  · rintro ⟨hw1, hw2⟩
    obtain ⟨z, hz1, rfl⟩ := exists_diskAut_eq hz hw1
    refine ⟨z, ?_, hz1, rfl⟩
    by_contra hcon
    rw [not_le] at hcon
    have := (himg _).mp ⟨z, hcon, rfl⟩
    linarith

/-- Disk automorphisms with opposite parameters are conjugate under the rotation `z ↦ -z`. -/
theorem diskAut_neg_neg (z₀ z : ℂ) : diskAut (-z₀) (-z) = -diskAut z₀ z := by
  unfold diskAut
  rw [map_neg, neg_mul_neg, ← neg_add, neg_div]

/-- If `diskAut z₀` maps the centred disk of radius `ρ` onto the disk of centre `c` and radius
`A`, then `diskAut (-z₀)` maps it onto the opposite disk, of centre `-c` and radius `A`. -/
theorem diskAut_neg_image {z₀ : ℂ} {ρ : ℝ} {c : ℂ} {A : ℝ}
    (himg : ∀ w : ℂ, (∃ z, ‖z‖ < ρ ∧ diskAut z₀ z = w) ↔ ‖w - c‖ < A) (w : ℂ) :
    (∃ z, ‖z‖ < ρ ∧ diskAut (-z₀) z = w) ↔ ‖w + c‖ < A := by
  have h := himg (-w)
  rw [show -w - c = -(w + c) by ring, norm_neg] at h
  rw [← h]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨-z, by rwa [norm_neg], by rw [← diskAut_neg_neg, neg_neg]⟩
  · rintro ⟨z, hz, hzw⟩
    exact ⟨-z, by rwa [norm_neg], by rw [diskAut_neg_neg, hzw, neg_neg]⟩

/-! ### The rescaling by `q = e^{π/3}` -/

/-- Multiplication by `q = e^{π/3}` multiplies moduli by `q`. -/
theorem norm_qStar_mul (p : ℂ) : ‖(qStar : ℂ) * p‖ = qStar * ‖p‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg qStar_pos.le]

/-- "rescale the remaining outer circle to unit radius.  The inner disk now has center of modulus
`qd` and radius `qa`": the rescaling `w ↦ q w` maps the disk of centre `p` and radius `aStar`
onto the disk of centre `q p` and radius `q · aStar`. -/
theorem rescaled_disk_iff (p w : ℂ) :
    ‖(qStar : ℂ) * w - (qStar : ℂ) * p‖ < qStar * aStar ↔ ‖w - p‖ < aStar := by
  rw [← mul_sub, norm_qStar_mul, mul_lt_mul_iff_right₀ qStar_pos]

/-- "To extract a concentric annulus of logarithmic width `π/3`": an inner disk of the normal
form (radius `aStar`, centre at distance `dStar` from zero) lies inside the circle of radius
`e^{-π/3} = 1/q`, so that the annulus `e^{-π/3} ≤ |w| < 1` is free (this is `q(d + a) < 1`). -/
theorem inner_disk_subset_ball {p w : ℂ} (hp : ‖p‖ = dStar) (hw : ‖w - p‖ < aStar) :
    ‖w‖ < Real.exp (-(π / 3)) := by
  have h1 : ‖w‖ ≤ ‖p‖ + ‖w - p‖ := by
    have := norm_add_le p (w - p)
    rwa [add_sub_cancel] at this
  have h2 := qStar_mul_lt_one
  have h3 : Real.exp (-(π / 3)) = 1 / qStar := by rw [Real.exp_neg, qStar, one_div]
  have h4 : ‖w‖ < dStar + aStar := by linarith
  rw [h3, lt_div_iff₀ qStar_pos]
  nlinarith [mul_pos qStar_pos (sub_pos.mpr h4)]

/-- After the rescaling by `q`, the inner disk (centre `q p`, `|p| = dStar`, radius `q · aStar`)
lies inside the unit disk. -/
theorem rescaled_disk_subset_unit_ball {p w : ℂ} (hp : ‖p‖ = dStar)
    (hw : ‖w - (qStar : ℂ) * p‖ < qStar * aStar) : ‖w‖ < 1 := by
  have h1 : ‖w‖ ≤ ‖(qStar : ℂ) * p‖ + ‖w - (qStar : ℂ) * p‖ := by
    have := norm_add_le ((qStar : ℂ) * p) (w - (qStar : ℂ) * p)
    rwa [add_sub_cancel] at this
  have h2 := qStar_mul_lt_one
  rw [norm_qStar_mul, hp] at h1
  linarith

/-! ### The origin is the hyperbolic midpoint of the inner disks -/

/-- "place the origin at the hyperbolic midpoint of the two inner disk centers" (Sec. S4): in the
normal form the two inner disks (radius `aStar`, opposite Euclidean centres `±p`, `|p| = dStar`)
are the images of one and the same centred disk `|z| < ρ` under the two disk automorphisms
`diskAut h` and `diskAut (-h)`.  In other words they are hyperbolic disks of equal hyperbolic
radius about the opposite points `h = diskAut h 0` and `-h = diskAut (-h) 0`, whose hyperbolic
midpoint is the origin (the rotation `w ↦ -w` about the origin is a hyperbolic isometry
exchanging them). -/
theorem inner_disks_hyperbolic_centers {p : ℂ} (hp : ‖p‖ = dStar) :
    ∃ (h : ℂ) (ρ : ℝ), ‖h‖ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ diskAut h 0 = h ∧ diskAut (-h) 0 = -h ∧
      (∀ w : ℂ, (∃ z, ‖z‖ < ρ ∧ diskAut h z = w) ↔ ‖w - p‖ < aStar) ∧
      (∀ w : ℂ, (∃ z, ‖z‖ < ρ ∧ diskAut (-h) z = w) ↔ ‖w + p‖ < aStar) := by
  have hlt : ‖p‖ + aStar < 1 := by rw [hp]; exact dStar_add_aStar_lt_one
  obtain ⟨h, ℓ, hh, hℓ, himg⟩ := exists_diskAut_image_center aStar_pos hlt
  refine ⟨h, Real.exp (-ℓ), hh, Real.exp_pos _, ?_, diskAut_zero h, diskAut_zero (-h), himg,
    diskAut_neg_image himg⟩
  rw [Real.exp_lt_one_iff]
  linarith

/-! ### Eq. (S3) for the constants `ellStar`, `lamStar` -/

/-- **Eq. (S3), existence** (M10(a) at `A = q a`, `Dc = q d`).  Let `p` be the centre of an inner
disk of the normal form (`|p| = dStar`).  The inner disk rescaled by `q = e^{π/3}` (centre `q p`,
radius `q · aStar`) is the image of the centred disk of radius `e^{-ellStar}` under a disk
automorphism `m(z) = (z + z₀)/(1 + z̄₀ z)` whose factor `λ = (1 + |z₀|²)/(1 - |z₀|²)` of Eq. (S2)
is `lamStar`. -/
theorem rescaled_disk_is_diskAut_image {p : ℂ} (hp : ‖p‖ = dStar) :
    ∃ z₀ : ℂ, ‖z₀‖ < 1 ∧ (1 + ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) = lamStar ∧
      ∀ w : ℂ, (∃ z, ‖z‖ < Real.exp (-ellStar) ∧ diskAut z₀ z = w) ↔
        ‖w - (qStar : ℂ) * p‖ < qStar * aStar := by
  have hA : 0 < qStar * aStar := mul_pos qStar_pos aStar_pos
  have hn : ‖(qStar : ℂ) * p‖ = qStar * dStar := by rw [norm_qStar_mul, hp]
  have hlt : ‖(qStar : ℂ) * p‖ + qStar * aStar < 1 := by
    rw [hn, ← mul_add]; exact qStar_mul_lt_one
  obtain ⟨z₀, ℓ, hz, hℓ, himg⟩ := exists_diskAut_image_center hA hlt
  obtain ⟨hc, hs⟩ := diskAut_image_forces_S3 hz hℓ hA himg
  rw [hn] at hc hs
  have hℓeq : ℓ = ellStar := eq_ellStar_of_cosh hℓ.le (hc.trans coshEll_eq_disk.symm)
  subst hℓeq
  exact ⟨z₀, hz, mul_right_cancel₀ sinh_ellStar_pos.ne' (hs.trans lamStar_mul_sinh_disk.symm),
    himg⟩

/-- **Eq. (S3), uniqueness: `ellStar` and `lamStar` are forced by the geometry.**  Let `p` be the
centre of an inner disk of the normal form (`|p| = dStar`).  If, for *some* `z₀` in the unit disk
and *some* real `ℓ`, the disk automorphism `diskAut z₀` maps the centred disk of radius `e^{-ℓ}`
onto the rescaled inner disk (centre `q p`, radius `q · aStar`), then `ℓ = ellStar` and
`(1 + |z₀|²)/(1 - |z₀|²) = lamStar`. -/
theorem ellStar_lamStar_forced {p z₀ : ℂ} {ℓ : ℝ} (hp : ‖p‖ = dStar) (hz : ‖z₀‖ < 1)
    (himg : ∀ w : ℂ, (∃ z, ‖z‖ < Real.exp (-ℓ) ∧ diskAut z₀ z = w) ↔
      ‖w - (qStar : ℂ) * p‖ < qStar * aStar) :
    ℓ = ellStar ∧ (1 + ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) = lamStar := by
  have hA : 0 < qStar * aStar := mul_pos qStar_pos aStar_pos
  have hA1 : qStar * aStar < 1 := by
    nlinarith [qStar_mul_lt_one, mul_pos qStar_pos dStar_pos]
  have hn : ‖(qStar : ℂ) * p‖ = qStar * dStar := by rw [norm_qStar_mul, hp]
  have hℓ : 0 < ℓ := pos_of_diskAut_image_subset hz hA1 (fun w => (himg w).mp)
  obtain ⟨hc, hs⟩ := diskAut_image_forces_S3 hz hℓ hA himg
  rw [hn] at hc hs
  have hℓeq : ℓ = ellStar := eq_ellStar_of_cosh hℓ.le (hc.trans coshEll_eq_disk.symm)
  subst hℓeq
  exact ⟨rfl, mul_right_cancel₀ sinh_ellStar_pos.ne' (hs.trans lamStar_mul_sinh_disk.symm)⟩

/-- The modulus of the parameter of the disk automorphism of Eq. (S3):
`|z₀|² = (λ - 1)/(λ + 1)` with `λ = lamStar`. -/
theorem norm_sq_diskAut_param {z₀ : ℂ} (hz : ‖z₀‖ < 1)
    (h : (1 + ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) = lamStar) :
    ‖z₀‖ ^ 2 = (lamStar - 1) / (lamStar + 1) := by
  have hk : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  have hl := one_le_lamStar
  rw [div_eq_iff hk.ne'] at h
  rw [eq_div_iff (by linarith)]
  linear_combination h

/-- **Eq. (S3) in the form of M10(a)** (`exists_diskAut_params` at `A = q a`, `Dc = q d`), with a
real parameter `z₀ = k ∈ [0, 1)` and the centre of the inner disk on the positive real axis: the
centre `k(1 - ρ²)/(1 - k²ρ²)` and the radius `ρ(1 - k²)/(1 - k²ρ²)` of the image of the centred
disk of radius `ρ = e^{-ellStar}` under `diskAut k` are `q · dStar` and `q · aStar`, and
`(1 + k²)/(1 - k²) = lamStar`. -/
theorem diskAut_params_star :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ (1 + k ^ 2) / (1 - k ^ 2) = lamStar ∧
      k * (1 - Real.exp (-ellStar) ^ 2) / (1 - k ^ 2 * Real.exp (-ellStar) ^ 2) =
        qStar * dStar ∧
      Real.exp (-ellStar) * (1 - k ^ 2) / (1 - k ^ 2 * Real.exp (-ellStar) ^ 2) =
        qStar * aStar ∧
      ∀ w : ℂ, (∃ z, ‖z‖ < Real.exp (-ellStar) ∧ diskAut (k : ℂ) z = w) ↔
        ‖w - ((qStar * dStar : ℝ) : ℂ)‖ < qStar * aStar := by
  have hA : 0 < qStar * aStar := mul_pos qStar_pos aStar_pos
  have hD : 0 ≤ qStar * dStar := (mul_pos qStar_pos dStar_pos).le
  have hlt : qStar * dStar + qStar * aStar < 1 := by
    rw [← mul_add]; exact qStar_mul_lt_one
  obtain ⟨k, ℓ, hk0, hk1, hℓ, hDc, hAeq, hc, hs⟩ := exists_diskAut_params hA hD hlt
  have hℓeq : ℓ = ellStar := eq_ellStar_of_cosh hℓ.le (hc.trans coshEll_eq_disk.symm)
  subst hℓeq
  have hlam : (1 + k ^ 2) / (1 - k ^ 2) = lamStar :=
    mul_right_cancel₀ sinh_ellStar_pos.ne' (hs.trans lamStar_mul_sinh_disk.symm)
  obtain ⟨k', hk0', hk1', hlam', himg⟩ :=
    diskAut_image_of_cosh hA hD hlt ellStar_pos (cosh_ellStar.trans coshEll_eq_disk)
      lamStar_mul_sinh_disk
  -- the two parameters agree, since `λ` determines `k ≥ 0`
  have hkk : k' = k := by
    have h1 : 0 < 1 - k ^ 2 := by nlinarith
    have h2 : 0 < 1 - k' ^ 2 := by nlinarith
    have h3 : (1 + k' ^ 2) / (1 - k' ^ 2) = (1 + k ^ 2) / (1 - k ^ 2) := by
      rw [← hlam', hlam]
    rw [div_eq_div_iff h2.ne' h1.ne'] at h3
    have h4 : k' ^ 2 = k ^ 2 := by linarith
    exact (sq_eq_sq₀ hk0' hk0).mp h4
  subst hkk
  exact ⟨k', hk0, hk1, hlam, hDc, hAeq, himg⟩

/-- "To extract a concentric annulus of logarithmic width `π/3`" (Sec. S4): the region between
the unit circle and an inner disk of the normal form (centre `p`, `|p| = dStar`, radius `aStar`)
is the disjoint union of the concentric annulus `e^{-π/3} ≤ |w| < 1` and the region between the
circle of radius `e^{-π/3}` and the inner disk. -/
theorem unit_disk_minus_inner_disk {p : ℂ} (hp : ‖p‖ = dStar) (w : ℂ) :
    (‖w‖ < 1 ∧ aStar ≤ ‖w - p‖) ↔
      ((Real.exp (-(π / 3)) ≤ ‖w‖ ∧ ‖w‖ < 1) ∨
        (‖w‖ < Real.exp (-(π / 3)) ∧ aStar ≤ ‖w - p‖)) := by
  have hexp : Real.exp (-(π / 3)) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith [Real.pi_pos]
  constructor
  · rintro ⟨hw1, hw2⟩
    by_cases hw : Real.exp (-(π / 3)) ≤ ‖w‖
    · exact Or.inl ⟨hw, hw1⟩
    · exact Or.inr ⟨not_le.mp hw, hw2⟩
  · rintro (⟨hw1, hw2⟩ | ⟨hw1, hw2⟩)
    · refine ⟨hw2, ?_⟩
      by_contra hcon
      have := inner_disk_subset_ball hp (not_le.mp hcon)
      linarith
    · exact ⟨hw1.trans hexp, hw2⟩

/-- **The sewing decomposition behind `P(Ω, v) = e^{-πD/3} U e^{-ℓD} v`** (Sec. S4, last
paragraph: "the transfer operator of the vacuum-filled annulus factors as `e^{-πD/3} U e^{-ℓD}`,
where `U` implements the disk automorphism for the remaining hole"; geometric content).  Let
`p`, `|p| = dStar`, be the centre of the remaining inner disk.  There is a disk automorphism
`m = diskAut z₀` with `(1 + |z₀|²)/(1 - |z₀|²) = lamStar` such that

* the rescaled inner disk (centre `q p`, radius `q · aStar`) is the image under `m` of the
  centred disk of radius `e^{-ellStar}`, and
* the region between the circle of radius `e^{-π/3}` and the inner disk,
  `{|w| < e^{-π/3}, |w - p| ≥ aStar}`, rescaled by `q = e^{π/3}`, is the image under `m` of the
  concentric annulus `e^{-ellStar} ≤ |z| < 1` of logarithmic width `ellStar`.

Together with `unit_disk_minus_inner_disk`, the region between the unit circle and the inner disk
is thus sewn from a concentric annulus of logarithmic width `π/3`, the disk automorphism `m`, and
a concentric annulus of logarithmic width `ellStar`. -/
theorem vacuum_annulus_decomposition {p : ℂ} (hp : ‖p‖ = dStar) :
    ∃ z₀ : ℂ, ‖z₀‖ < 1 ∧ (1 + ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) = lamStar ∧
      (∀ w : ℂ, (∃ z, ‖z‖ < Real.exp (-ellStar) ∧ diskAut z₀ z = w) ↔
        ‖w - (qStar : ℂ) * p‖ < qStar * aStar) ∧
      (∀ w : ℂ, (∃ z, Real.exp (-ellStar) ≤ ‖z‖ ∧ ‖z‖ < 1 ∧ diskAut z₀ z = (qStar : ℂ) * w) ↔
        (‖w‖ < Real.exp (-(π / 3)) ∧ aStar ≤ ‖w - p‖)) := by
  obtain ⟨z₀, hz, hlam, himg⟩ := rescaled_disk_is_diskAut_image hp
  refine ⟨z₀, hz, hlam, himg, fun w => ?_⟩
  have hq := qStar_pos
  have hρ : Real.exp (-ellStar) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ellStar_pos])
  have hexp : Real.exp (-(π / 3)) = 1 / qStar := by rw [Real.exp_neg, qStar, one_div]
  have hsc : qStar * aStar ≤ ‖(qStar : ℂ) * w - (qStar : ℂ) * p‖ ↔ aStar ≤ ‖w - p‖ := by
    rw [← not_lt, ← not_lt, rescaled_disk_iff]
  rw [diskAut_image_annulus hz hρ himg ((qStar : ℂ) * w), norm_qStar_mul, hsc, hexp,
    lt_div_iff₀ hq, mul_comm]

/-! ### Summary -/

/-- **Summary of Sec. S4: the constants `ellStar` and `lamStar` are the geometric quantities of
the paper.**  With `ω = exp(2πi/3)`:

* (A) `s_* = sin(π/12)`, `0 < s_* < √3/2`, and the three round disks `|t - ω^k| < s_*` (in the
  coordinate rescaled by the centre `capCenter = (1+b²)/(1-b²)`, `b = tan(π/24)`) lie in the three
  caps, i.e. the components of `|t³ - √2| < 1` containing the cube roots of unity.
* (B) `C = Cinv = 11 + 6√3` is the common inversive distance of the three circles,
  `C = 3/(2s_*²) - 1 = (2d² - a²)/a² = (1 - d² + a²)/(2a)` with `a = aStar`, `d = dStar`.
* (C) Normal form: there are a Möbius transformation `M` and a point `p`, `|p| = d`, such that
  `M` maps the circle `|z - 1| = s_*` to the unit circle, the disk `|z - 1| < s_*` to
  `{|w| > 1}` (the unit circle is seen from inside), and the disks `|z - ω| < s_*`,
  `|z - ω²| < s_*` to the disks `|w ∓ p| < a`; `M` intertwines `z ↦ conj z` with the reflection
  `w ↦ -conj w`, which exchanges the two inner disks.
* (C') The values `a = aStar`, `d = dStar` are forced: any Möbius transformation with these
  mapping properties onto disks `|w ∓ p| < a'` has `a' = aStar`, `|p| = dStar`.
* (C'') The origin is the hyperbolic midpoint of the two inner disks: they are the images of one
  centred disk `|z| < ρ` under two disk automorphisms `diskAut (±h)` with opposite parameters,
  i.e. hyperbolic disks of equal radius about the opposite points `±h`.
* (D) `q = e^{π/3}`, `q(d + a) < 1`: an inner disk lies inside the circle of radius `e^{-π/3}`,
  so that the region between the unit circle and the inner disk is the union of the concentric
  annulus `e^{-π/3} ≤ |w| < 1` of logarithmic width `π/3` and the region between the circle of
  radius `e^{-π/3}` and the inner disk; after rescaling by `q` the inner disk has centre of
  modulus `q d` and radius `q a`.
* (E) Eq. (S3), existence: for every `p` with `|p| = d`, the rescaled inner disk (centre `q p`,
  radius `q a`) is the image of the centred disk of radius `e^{-ellStar}` under a disk
  automorphism `m = diskAut z₀` with `(1 + |z₀|²)/(1 - |z₀|²) = lamStar` (the factor `λ` of
  Eq. (S2)); moreover the region between the circle of radius `e^{-π/3}` and the inner disk,
  rescaled by `q`, is the image under `m` of the annulus `e^{-ellStar} ≤ |z| < 1` (with (D): the
  sewing decomposition behind the transfer operator `e^{-πD/3} U e^{-ℓD}`).
* (E') Eq. (S3), uniqueness: every representation of the rescaled inner disk as the image of a
  centred disk of radius `e^{-ℓ}` under a disk automorphism `diskAut z₀` has `ℓ = ellStar` and
  `(1 + |z₀|²)/(1 - |z₀|²) = lamStar`.
* (F) Eq. (S3) itself: `cosh ℓ = (1 - q²d² + q²a²)/(2qa)`, `λ sinh ℓ = (1 + q²d² - q²a²)/(2qa)`,
  with `ℓ = ellStar > 0` and `λ = lamStar ≥ 1`.
* (G) The consequences used in the main bound (restated from `Constants.lean`):
  `λ² = 1 + (C+1)/(2 sinh² ℓ)`, `7.20 < cosh ℓ < 7.22`, `ℓ < 8/3`, `λ < 10/9`, and Eq. (S4),
  `35π/288 + 5λℓ/24 < 1`. -/
theorem geometry_summary :
    -- (A) the radius `s_*` and the caps
    (sStar = Real.sin (π / 12) ∧ 0 < sStar ∧ sStar < √3 / 2) ∧
    (∀ (k : Fin 3) (t : ℂ), ‖t - ω ^ (k : ℕ)‖ < sStar → (capCenter : ℂ) * t ∈ cap k) ∧
    -- (B) the inversive distance `C`
    (Cinv = 11 + 6 * √3 ∧
      Cinv = 3 / (2 * sStar ^ 2) - 1 ∧
      Cinv = (2 * dStar ^ 2 - aStar ^ 2) / aStar ^ 2 ∧
      Cinv = (1 - dStar ^ 2 + aStar ^ 2) / (2 * aStar)) ∧
    (inversiveDist 1 sStar ω sStar = Cinv ∧
      inversiveDist 1 sStar (ω ^ 2) sStar = Cinv ∧
      inversiveDist ω sStar (ω ^ 2) sStar = Cinv) ∧
    (∀ p : ℂ, ‖p‖ = dStar →
      inversiveDist p aStar (-p) aStar = Cinv ∧
      inversiveDist 0 (-1) p aStar = Cinv ∧
      inversiveDist 0 (-1) (-p) aStar = Cinv) ∧
    -- (C) the normal form
    (0 < aStar ∧ aStar < dStar ∧ dStar + aStar < 1) ∧
    (∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ), M.det ≠ 0 ∧ ‖p‖ = dStar ∧
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - 1‖ = sStar ↔ ‖mobius M z‖ = 1)) ∧
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - 1‖ < sStar ↔ 1 < ‖mobius M z‖)) ∧
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - ω‖ < sStar ↔ ‖mobius M z - p‖ < aStar)) ∧
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - ω ^ 2‖ < sStar ↔ ‖mobius M z + p‖ < aStar)) ∧
      (∀ z, mobius M (conj z) = -conj (mobius M z)) ∧
      (∀ w : ℂ, ‖-conj w‖ = ‖w‖ ∧ ‖-conj w - p‖ = ‖w + p‖)) ∧
    -- (C') the parameters of the normal form are forced
    (∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ) (a : ℝ), M.det ≠ 0 → 0 < a →
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - 1‖ < sStar ↔ 1 < ‖mobius M z‖)) →
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - ω‖ < sStar ↔ ‖mobius M z - p‖ < a)) →
      (∀ z, M 1 0 * z + M 1 1 ≠ 0 → (‖z - ω ^ 2‖ < sStar ↔ ‖mobius M z + p‖ < a)) →
      a = aStar ∧ ‖p‖ = dStar) ∧
    -- (C'') the origin is the hyperbolic midpoint of the two inner disks
    (∀ p : ℂ, ‖p‖ = dStar →
      ∃ (h : ℂ) (ρ : ℝ), ‖h‖ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ diskAut h 0 = h ∧ diskAut (-h) 0 = -h ∧
        (∀ w : ℂ, (∃ z, ‖z‖ < ρ ∧ diskAut h z = w) ↔ ‖w - p‖ < aStar) ∧
        (∀ w : ℂ, (∃ z, ‖z‖ < ρ ∧ diskAut (-h) z = w) ↔ ‖w + p‖ < aStar)) ∧
    -- (D) the rescaling by `q = e^{π/3}`
    (qStar = Real.exp (π / 3) ∧ qStar * (dStar + aStar) < 1) ∧
    (∀ p w : ℂ, ‖p‖ = dStar → ‖w - p‖ < aStar → ‖w‖ < Real.exp (-(π / 3))) ∧
    (∀ p w : ℂ, ‖p‖ = dStar →
      ((‖w‖ < 1 ∧ aStar ≤ ‖w - p‖) ↔
        ((Real.exp (-(π / 3)) ≤ ‖w‖ ∧ ‖w‖ < 1) ∨
          (‖w‖ < Real.exp (-(π / 3)) ∧ aStar ≤ ‖w - p‖)))) ∧
    (∀ p w : ℂ, ‖(qStar : ℂ) * w - (qStar : ℂ) * p‖ < qStar * aStar ↔ ‖w - p‖ < aStar) ∧
    -- (E) Eq. (S3): the rescaled inner disk as the image of a centred disk, and the sewing
    -- decomposition of the vacuum-filled annulus
    (∀ p : ℂ, ‖p‖ = dStar →
      ∃ z₀ : ℂ, ‖z₀‖ < 1 ∧ (1 + ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) = lamStar ∧
        (∀ w : ℂ, (∃ z, ‖z‖ < Real.exp (-ellStar) ∧ diskAut z₀ z = w) ↔
          ‖w - (qStar : ℂ) * p‖ < qStar * aStar) ∧
        (∀ w : ℂ,
          (∃ z, Real.exp (-ellStar) ≤ ‖z‖ ∧ ‖z‖ < 1 ∧ diskAut z₀ z = (qStar : ℂ) * w) ↔
            (‖w‖ < Real.exp (-(π / 3)) ∧ aStar ≤ ‖w - p‖))) ∧
    -- (E') Eq. (S3): `ℓ` and `λ` are forced
    (∀ (p z₀ : ℂ) (ℓ : ℝ), ‖p‖ = dStar → ‖z₀‖ < 1 →
      (∀ w : ℂ, (∃ z, ‖z‖ < Real.exp (-ℓ) ∧ diskAut z₀ z = w) ↔
        ‖w - (qStar : ℂ) * p‖ < qStar * aStar) →
      ℓ = ellStar ∧ (1 + ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) = lamStar) ∧
    -- (F) Eq. (S3)
    (0 < ellStar ∧ 1 ≤ lamStar ∧
      Real.cosh ellStar =
        (1 - qStar ^ 2 * dStar ^ 2 + qStar ^ 2 * aStar ^ 2) / (2 * qStar * aStar) ∧
      lamStar * Real.sinh ellStar =
        (1 + qStar ^ 2 * dStar ^ 2 - qStar ^ 2 * aStar ^ 2) / (2 * qStar * aStar)) ∧
    -- (G) the consequences of Eq. (S3) used in the main bound, and Eq. (S4)
    (lamStar ^ 2 = 1 + (Cinv + 1) / (2 * Real.sinh ellStar ^ 2) ∧
      7.20 < Real.cosh ellStar ∧ Real.cosh ellStar < 7.22 ∧
      ellStar < 8 / 3 ∧ lamStar < 10 / 9 ∧
      35 * π / 288 + 5 * lamStar * ellStar / 24 < 1) := by
  have hcosh := cosh_ellStar
  refine ⟨⟨sStar_eq_sin, sStar_pos, sStar_lt⟩,
    fun k t ht => three_round_disks_in_cap_components k ht,
    ⟨rfl, Cinv_eq_sStar, inversive_inner.symm, inversive_outer.symm⟩,
    inversive_chain_sStar,
    fun p hp => inversiveDist_normal_form_star hp,
    ⟨aStar_pos, aStar_lt_dStar, dStar_add_aStar_lt_one⟩,
    exists_three_disks_normal_form_sStar,
    fun M p a hM ha h1 h2 h3 => normal_form_params_forced_sStar hM ha h1 h2 h3,
    fun p hp => inner_disks_hyperbolic_centers hp,
    ⟨rfl, qStar_mul_lt_one⟩,
    fun p w hp hw => inner_disk_subset_ball hp hw,
    fun p w hp => unit_disk_minus_inner_disk hp w,
    rescaled_disk_iff,
    fun p hp => vacuum_annulus_decomposition hp,
    fun p z₀ ℓ hp hz himg => ellStar_lamStar_forced hp hz himg,
    ⟨ellStar_pos, one_le_lamStar, cosh_ellStar, lamStar_mul_sinh⟩,
    ⟨lamStar_sq, hcosh ▸ coshEll_gt, hcosh ▸ coshEll_lt, ellStar_lt, lamStar_lt,
      coefficient_lt_one⟩⟩

end ImpurityBound.Geometry

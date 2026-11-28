import Mathlib

/-!
# The three round disks inscribed in the caps of the replica surface

This file formalizes the **first paragraph of Sec. S4** ("The replica geometry at the symmetric
cross ratio") of the paper *Bulk Entanglement Bounds Quantum Impurity Entropy from Below*,
sentence by sentence:

* "In the coordinate `t` of Sec. S3, one cap is the component of `|t³ - √2| < 1` containing
  `t = 1`."  The region is `capRegion`, its three caps are `cap k` (the connected component of
  `capRegion` containing the cube root of unity `ω^k`, `ω = e^{2πi/3}`); see `cap_zero`,
  `cubeRoot_mem_cap`, `isConnected_cap`, `cap_disjoint` (the three caps are pairwise disjoint),
  `capRegion_eq_iUnion_cap` (there are no other components: the region is the union of the three
  caps) and `cap_rotate` (the caps are rotations of each other by `2π/3`).
* "Put `y = (1 - t)/(1 + t)`.  Since `(1 - t³)/(1 + t³) = y(3 + y²)/(1 + 3y²)`, the cap is the
  component containing `y = 0` on which this rational function has modulus less than `√2 - 1`."
  `cayley_cube` is the rational identity, `disk_sqrt_two_iff` is the equivalence
  `|w - √2| < 1 ↔ |(1 - w)/(1 + w)| < √2 - 1`, and `cap_iff_cayley` combines the two.
* "For `|y| ≤ b < 1/√3`, the triangle inequality gives
  `|y(3 + y²)/(1 + 3y²)| = |3y - 8y³/(1 + 3y²)| ≤ 3b + 8b³/(1 - 3b²) = tan(3 arctan b)`."
  `cayley_cube_split`, `norm_cayley_cube_le`, `tan_three_arctan`.
* "Since `√2 - 1 = tan(π/8)`, the disk `|y| < b` with `b = tan(π/24)` is contained in the cap."
  `tan_pi_div_eight`, `cap_contains_disk` (the disk lies in the region `|t³ - √2| < 1`) and
  `cayley_image_disk_subset_cap` (it lies in the component containing `t = 1`).
* "Its image in the `t`-plane has center `(1 + b²)/(1 - b²)` and radius `2b/(1 - b²)`."
  `cayley_disk_image` (pointwise form) and `cayley_image_ball` (as an equality of sets);
  the centre and radius for `b = tan(π/24)` are `capCenter` and `capRadius`.
* "The other two caps contain its rotations by `2π/3`."  `ball_subset_cap`: the disk of radius
  `capRadius` about `capCenter * ω^k` lies in `cap k`.
* "After rescaling the centers to the cube roots of unity, the common radius is
  `s_* = 2b/(1 + b²) = sin(π/12)`."  `sStar`, `sStar_eq_ratio`, `sStar_eq_sin`, `sStar_sq`, and
  `three_round_disks_in_caps` / `three_round_disks_in_cap_components`: the three round disks
  `|t - ω^k| < s_*`, scaled back by `capCenter`, lie in the three caps.  They are pairwise
  disjoint because `s_* < √3/2` (`sStar_lt`, `three_round_disks_disjoint`).

It also formalizes one sentence of **Sec. S3** about the same caps:

* "The other reflection, `t ↦ conj t`, preserves the disk containing `t = 1` and interchanges the
  other two."  Complex conjugation maps the region `|t³ - √2| < 1` onto itself
  (`conj_mem_capRegion_iff`, `conj_image_capRegion`, since `conj(t)³ - √2 = conj(t³ - √2)`), maps
  `cap 0` onto itself and exchanges `cap 1` and `cap 2` (`cap_conj_zero`, `cap_conj_one`,
  `cap_conj_two`, collected in `conj_caps`; uniformly `cap_conj : conj '' cap k = cap (-k)` with
  `-k` in `Fin 3`, and `conj_mem_cap_iff` pointwise), because the caps are the connected
  components containing `ω^k` and `conj ω = ω²` (`Caps.conj_omega`).  The inscribed round disks
  are permuted in the same way (`conj_image_ball`).

Everything is proved unconditionally; no statement of the paper is weakened.  The paper's
`b`, `s_*` are `bStar = tan(π/24)` and `sStar`.  Statements about "the cap" are given both in the
elementary form of the blueprint (membership in the region `|t³ - √2| < 1`) and in the stronger
form with connected components.  Auxiliary lemmas live in the sub-namespace
`ImpurityBound.Geometry.Caps`.

Of Sec. S4 only the first paragraph is treated here.  The numerical constants derived from
`s_* = sin(π/12)` (the rest of Sec. S4) are in `ImpurityBound.Geometry.Constants`, the Möbius
geometry is in `ImpurityBound.Geometry.Mobius`; neither is imported.  The statement of Sec. S3
that the caps are *simply* connected is not needed for the estimates and is not formalized.
-/

namespace ImpurityBound.Geometry

open Real
open scoped ComplexConjugate

/-- The primitive cube root of unity `ω = e^{2πi/3}` (same expression as in
`ImpurityBound.Geometry.Mobius`). -/
local notation "ω" => Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

/-! ### Auxiliary lemmas -/

namespace Caps

theorem norm_lt_iff_normSq_lt {u : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    ‖u‖ < R ↔ Complex.normSq u < R ^ 2 := by
  rw [← Complex.sq_norm]
  exact (sq_lt_sq₀ (norm_nonneg u) hR).symm

theorem lt_iff_of_sub_eq_mul {A B C D m : ℝ} (hm : 0 < m) (h : C - D = m * (A - B)) :
    A < B ↔ C < D := by
  constructor
  · intro hAB
    nlinarith [mul_pos hm (sub_pos.mpr hAB)]
  · intro hCD
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hcon)]

theorem one_lt_sqrt_two : (1 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_two_lt_two : √2 < (2 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem one_div_sqrt_three_lt_one : 1 / √3 < (1 : ℝ) := by
  have h3 : (1 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [div_lt_one (by linarith)]; exact h3

/-- `b < 1/√3` (and `0 ≤ b`) means `3b² < 1`. -/
theorem three_mul_sq_lt_one {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / √3) : 3 * b ^ 2 < 1 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : (0 : ℝ) < √3 := by positivity
  rw [lt_div_iff₀ h3pos] at hb
  nlinarith

theorem one_add_ne_zero_of_norm_lt_one {y : ℂ} (hy : ‖y‖ < 1) : 1 + y ≠ 0 := by
  intro h
  have : y = -1 := by linear_combination h
  rw [this] at hy
  simp at hy

/-- The Cayley map `s ↦ (1 - s)/(1 + s)` is an involution. -/
theorem cayley_involutive {s : ℂ} (hs : 1 + s ≠ 0) :
    1 + (1 - s) / (1 + s) ≠ 0 ∧ (1 - (1 - s) / (1 + s)) / (1 + (1 - s) / (1 + s)) = s := by
  have h1y : 1 + (1 - s) / (1 + s) = 2 / (1 + s) := by field_simp; ring
  have h1my : 1 - (1 - s) / (1 + s) = 2 * s / (1 + s) := by field_simp; ring
  refine ⟨by rw [h1y]; exact div_ne_zero two_ne_zero hs, ?_⟩
  rw [h1my, h1y]; field_simp

/-- The triple-angle formula `tan(3 arctan b) = (3b - b³)/(1 - 3b²)`. -/
theorem tan_three_mul_arctan (b : ℝ) (hb : 1 - 3 * b ^ 2 ≠ 0) :
    Real.tan (3 * Real.arctan b) = (3 * b - b ^ 3) / (1 - 3 * b ^ 2) := by
  have hc : Real.cos (Real.arctan b) ≠ 0 := (Real.cos_arctan_pos b).ne'
  have hs : Real.sin (Real.arctan b) = b * Real.cos (Real.arctan b) := by
    have := Real.tan_arctan b
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hc] at this
    exact this
  have hcs : Real.cos (Real.arctan b) ^ 2 * (1 + b ^ 2) = 1 := by
    have := Real.sin_sq_add_cos_sq (Real.arctan b)
    rw [hs] at this
    nlinarith
  have hden : 4 * Real.cos (Real.arctan b) ^ 3 - 3 * Real.cos (Real.arctan b)
      = Real.cos (Real.arctan b) ^ 3 * (1 - 3 * b ^ 2) := by
    linear_combination (3 * Real.cos (Real.arctan b)) * hcs
  rw [Real.tan_eq_sin_div_cos, Real.sin_three_mul, Real.cos_three_mul, hs, hden,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hc) hb) hb]
  linear_combination (-3 * b * Real.cos (Real.arctan b) * (1 - 3 * b ^ 2)) * hcs

end Caps

/-! ### Trigonometric values -/

/-- "Since `√2 - 1 = tan(π/8)`" (Sec. S4). -/
theorem tan_pi_div_eight : Real.tan (π / 8) = √2 - 1 := by
  have h4 : Real.tan (2 * (π / 8)) = 1 := by
    rw [show 2 * (π / 8) = π / 4 by ring, Real.tan_pi_div_four]
  rw [Real.tan_two_mul] at h4
  have hpos : 0 < Real.tan (π / 8) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have hne : 1 - Real.tan (π / 8) ^ 2 ≠ 0 := by
    intro h; rw [h] at h4; simp at h4
  rw [div_eq_iff hne] at h4
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0 : ℝ) < √2 := by positivity
  have hmul : (Real.tan (π / 8) + 1 - √2) * (Real.tan (π / 8) + 1 + √2) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hmul with h | h
  · linarith
  · linarith

/-- The last equality of the displayed estimate of Sec. S4:
`3b + 8b³/(1 - 3b²) = tan(3 arctan b)` for `0 ≤ b < 1/√3`.  (The identity holds whenever
`1 - 3b² ≠ 0`, see `Caps.tan_three_mul_arctan`.) -/
theorem tan_three_arctan {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / √3) :
    Real.tan (3 * Real.arctan b) = 3 * b + 8 * b ^ 3 / (1 - 3 * b ^ 2) := by
  have h := Caps.three_mul_sq_lt_one hb0 hb
  have hne : 1 - 3 * b ^ 2 ≠ 0 := by linarith
  rw [Caps.tan_three_mul_arctan b hne]
  field_simp
  ring

/-! ### The coordinate `y = (1 - t)/(1 + t)` -/

/-- "Put `y = (1 - t)/(1 + t)`.  Since `(1 - t³)/(1 + t³) = y(3 + y²)/(1 + 3y²)`" (Sec. S4). -/
theorem cayley_cube (t : ℂ) (h1 : 1 + t ≠ 0) (h3 : 1 + t ^ 3 ≠ 0) :
    (1 - t ^ 3) / (1 + t ^ 3)
      = (fun y : ℂ => y * (3 + y ^ 2) / (1 + 3 * y ^ 2)) ((1 - t) / (1 + t)) := by
  have hfac : 1 + t ^ 3 = (1 + t) * (1 - t + t ^ 2) := by ring
  have hq : 1 - t + t ^ 2 ≠ 0 := by
    intro h; apply h3; rw [hfac, h, mul_zero]
  have hden : 1 + 3 * ((1 - t) / (1 + t)) ^ 2 = 4 * (1 - t + t ^ 2) / (1 + t) ^ 2 := by
    field_simp; ring
  show (1 - t ^ 3) / (1 + t ^ 3)
      = (1 - t) / (1 + t) * (3 + ((1 - t) / (1 + t)) ^ 2) / (1 + 3 * ((1 - t) / (1 + t)) ^ 2)
  rw [hden, hfac]
  field_simp
  ring

/-- The first equality of the displayed estimate of Sec. S4:
`y(3 + y²)/(1 + 3y²) = 3y - 8y³/(1 + 3y²)`. -/
theorem cayley_cube_split (y : ℂ) (hy : 1 + 3 * y ^ 2 ≠ 0) :
    y * (3 + y ^ 2) / (1 + 3 * y ^ 2) = 3 * y - 8 * y ^ 3 / (1 + 3 * y ^ 2) := by
  rw [div_eq_iff hy, sub_mul, div_mul_cancel₀ _ hy]
  ring

/-- The displayed estimate of Sec. S4: "For `|y| ≤ b < 1/√3`, the triangle inequality gives
`|y(3 + y²)/(1 + 3y²)| ≤ 3b + 8b³/(1 - 3b²)`". -/
theorem norm_cayley_cube_le {y : ℂ} {b : ℝ} (hy : ‖y‖ ≤ b) (hb : b < 1 / √3) :
    ‖y * (3 + y ^ 2) / (1 + 3 * y ^ 2)‖ ≤ 3 * b + 8 * b ^ 3 / (1 - 3 * b ^ 2) := by
  have hb0 : 0 ≤ b := (norm_nonneg y).trans hy
  have hb2 : 3 * b ^ 2 < 1 := Caps.three_mul_sq_lt_one hb0 hb
  have hy2 : ‖y‖ ^ 2 ≤ b ^ 2 := by gcongr
  have hden : 1 - 3 * b ^ 2 ≤ ‖1 + 3 * y ^ 2‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖3 * y ^ 2‖ ≤ ‖1 + 3 * y ^ 2‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(3 * y ^ 2))
      simpa [sub_neg_eq_add] using this
    have h2 : ‖3 * y ^ 2‖ = 3 * ‖y‖ ^ 2 := by simp
    rw [norm_one, h2] at h1
    linarith
  have hne : 1 + 3 * y ^ 2 ≠ 0 := by
    intro h; rw [h, norm_zero] at hden; linarith
  rw [cayley_cube_split y hne]
  have h3y : ‖3 * y‖ ≤ 3 * b := by
    rw [norm_mul]; simp; linarith
  have h8 : ‖8 * y ^ 3 / (1 + 3 * y ^ 2)‖ ≤ 8 * b ^ 3 / (1 - 3 * b ^ 2) := by
    rw [norm_div, norm_mul, norm_pow]
    have : ‖(8 : ℂ)‖ = 8 := by simp
    rw [this]
    have hy3 : ‖y‖ ^ 3 ≤ b ^ 3 := by gcongr
    apply div_le_div₀ (by positivity) (by linarith) (by linarith) hden
  calc ‖3 * y - 8 * y ^ 3 / (1 + 3 * y ^ 2)‖
      ≤ ‖3 * y‖ + ‖8 * y ^ 3 / (1 + 3 * y ^ 2)‖ := norm_sub_le _ _
    _ ≤ 3 * b + 8 * b ^ 3 / (1 - 3 * b ^ 2) := add_le_add h3y h8

/-- The disk `|w - √2| < 1` in the Cayley coordinate: `|w - √2| < 1 ↔ |(1 - w)/(1 + w)| < √2 - 1`
(applied with `w = t³` in Sec. S4). -/
theorem disk_sqrt_two_iff (w : ℂ) (hw : 1 + w ≠ 0) :
    ‖w - (√2 : ℝ)‖ < 1 ↔ ‖(1 - w) / (1 + w)‖ < √2 - 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2gt : (1 : ℝ) < √2 := Caps.one_lt_sqrt_two
  have hpos : 0 < ‖1 + w‖ := norm_pos_iff.mpr hw
  have e1 : Complex.normSq (w - (√2 : ℝ)) = (w.re - √2) ^ 2 + w.im ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have e2 : Complex.normSq (1 - w) = (1 - w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have e3 : Complex.normSq (1 + w) = (1 + w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [norm_div, div_lt_iff₀ hpos, Caps.norm_lt_iff_normSq_lt zero_le_one,
    Caps.norm_lt_iff_normSq_lt (mul_nonneg (by linarith) hpos.le), mul_pow, Complex.sq_norm,
    e1, e2, e3]
  apply Caps.lt_iff_of_sub_eq_mul (m := 2 * √2 - 2) (by linarith)
  linear_combination (-(1 + w.re) ^ 2 - w.im ^ 2 - 2 * √2 + 2 + 4 * w.re) * h2

/-- "the cap is the [set] on which this rational function has modulus less than `√2 - 1`"
(Sec. S4): in the coordinate `y = (1 - t)/(1 + t)` the condition `|t³ - √2| < 1` reads
`|y(3 + y²)/(1 + 3y²)| < √2 - 1`. -/
theorem cap_iff_cayley (t : ℂ) (h1 : 1 + t ≠ 0) (h3 : 1 + t ^ 3 ≠ 0) :
    ‖t ^ 3 - (√2 : ℝ)‖ < 1 ↔
      ‖(fun y : ℂ => y * (3 + y ^ 2) / (1 + 3 * y ^ 2)) ((1 - t) / (1 + t))‖ < √2 - 1 := by
  rw [disk_sqrt_two_iff _ h3, cayley_cube t h1 h3]

/-! ### The inscribed disk `|y| < tan(π/24)` -/

/-- The radius `b = tan(π/24)` of the disk in the `y`-coordinate (Sec. S4). -/
noncomputable def bStar : ℝ := Real.tan (π / 24)

theorem bStar_pos : 0 < bStar :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])

/-- `b = tan(π/24) < tan(π/6) = 1/√3`, so the estimate `norm_cayley_cube_le` applies. -/
theorem bStar_lt : bStar < 1 / √3 := by
  rw [← Real.tan_pi_div_six]
  exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])

theorem bStar_lt_one : bStar < 1 := bStar_lt.trans Caps.one_div_sqrt_three_lt_one

/-- `3b + 8b³/(1 - 3b²) = tan(3 arctan b) = tan(π/8) = √2 - 1` at `b = tan(π/24)`. -/
theorem bStar_bound_eq : 3 * bStar + 8 * bStar ^ 3 / (1 - 3 * bStar ^ 2) = √2 - 1 := by
  rw [← tan_three_arctan bStar_pos.le bStar_lt, bStar,
    Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    show 3 * (π / 24) = π / 8 by ring, tan_pi_div_eight]

/-- The disk `|y| < tan(π/24)` lies in the cap `|t³ - √2| < 1`, `t = (1-y)/(1+y)`
("Since `√2 - 1 = tan(π/8)`, the disk `|y| < b` with `b = tan(π/24)` is contained in the cap",
Sec. S4).  See `cayley_image_disk_subset_cap` for the statement with connected components. -/
theorem cap_contains_disk {y : ℂ} (hy : ‖y‖ < Real.tan (π / 24)) :
    ‖((1 - y) / (1 + y)) ^ 3 - (√2 : ℝ)‖ < 1 := by
  have hy3 : ‖y‖ < 1 / √3 := hy.trans bStar_lt
  have hy1 : ‖y‖ < 1 := hy3.trans Caps.one_div_sqrt_three_lt_one
  have h1y : 1 + y ≠ 0 := Caps.one_add_ne_zero_of_norm_lt_one hy1
  have hden : 1 + 3 * y ^ 2 ≠ 0 := by
    intro h
    have h1 : 3 * y ^ 2 = -1 := by linear_combination h
    have h2 : ‖3 * y ^ 2‖ = 1 := by rw [h1]; simp
    have h3 : ‖3 * y ^ 2‖ = 3 * ‖y‖ ^ 2 := by simp
    have := Caps.three_mul_sq_lt_one (norm_nonneg y) hy3
    linarith
  set t := (1 - y) / (1 + y) with ht
  have h1t : 1 + t = 2 / (1 + y) := by rw [ht]; field_simp; ring
  have h1t0 : 1 + t ≠ 0 := (Caps.cayley_involutive h1y).1
  have hty : (1 - t) / (1 + t) = y := (Caps.cayley_involutive h1y).2
  have h1t3 : 1 + t ^ 3 ≠ 0 := by
    have : 1 + t ^ 3 = 2 * (1 + 3 * y ^ 2) / (1 + y) ^ 3 := by rw [ht]; field_simp; ring
    rw [this]
    exact div_ne_zero (mul_ne_zero two_ne_zero hden) (pow_ne_zero 3 h1y)
  have hcube := cayley_cube t h1t0 h1t3
  rw [hty] at hcube
  rw [disk_sqrt_two_iff _ h1t3, hcube]
  have harc : Real.arctan ‖y‖ < π / 24 := by
    have := Real.arctan_strictMono hy
    rwa [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
  have harc0 : 0 ≤ Real.arctan ‖y‖ := Real.arctan_nonneg.mpr (norm_nonneg y)
  calc ‖y * (3 + y ^ 2) / (1 + 3 * y ^ 2)‖
      ≤ 3 * ‖y‖ + 8 * ‖y‖ ^ 3 / (1 - 3 * ‖y‖ ^ 2) := norm_cayley_cube_le le_rfl hy3
    _ = Real.tan (3 * Real.arctan ‖y‖) := (tan_three_arctan (norm_nonneg y) hy3).symm
    _ < Real.tan (π / 8) :=
        Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith [Real.pi_pos])
          (by linarith)
    _ = √2 - 1 := tan_pi_div_eight

/-- Image of `|y| < b` in the `t`-plane: centre `(1+b²)/(1-b²)`, radius `2b/(1-b²)`
("Its image in the `t`-plane has center `(1 + b²)/(1 - b²)` and radius `2b/(1 - b²)`",
Sec. S4).  Pointwise form; see `cayley_image_ball` for the equality of sets. -/
theorem cayley_disk_image {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (y : ℂ) (hy : 1 + y ≠ 0) :
    ‖y‖ < b ↔
      ‖(1 - y) / (1 + y) - (((1 + b ^ 2) / (1 - b ^ 2) : ℝ) : ℂ)‖ < 2 * b / (1 - b ^ 2) := by
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith
  have hbC : (1 : ℂ) - (b : ℂ) ^ 2 ≠ 0 := by
    have : ((1 - b ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb2.ne'
    simpa using this
  have hpos : 0 < ‖1 + y‖ := norm_pos_iff.mpr hy
  have hdiff : (1 - y) / (1 + y) - (((1 + b ^ 2) / (1 - b ^ 2) : ℝ) : ℂ)
      = (-2 : ℂ) * (y + ((b ^ 2 : ℝ) : ℂ)) / ((1 + y) * ((1 - b ^ 2 : ℝ) : ℂ)) := by
    push_cast
    field_simp
    ring
  have hnorm : ‖(1 - y) / (1 + y) - (((1 + b ^ 2) / (1 - b ^ 2) : ℝ) : ℂ)‖
      = 2 * ‖y + ((b ^ 2 : ℝ) : ℂ)‖ / (‖1 + y‖ * (1 - b ^ 2)) := by
    rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb2.le]
    simp
  have e1 : Complex.normSq (y + ((b ^ 2 : ℝ) : ℂ)) = (y.re + b ^ 2) ^ 2 + y.im ^ 2 := by
    rw [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have e2 : Complex.normSq (1 + y) = (1 + y.re) ^ 2 + y.im ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have e3 : Complex.normSq y = y.re ^ 2 + y.im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  have step1 : ‖y‖ < b ↔ ‖y + ((b ^ 2 : ℝ) : ℂ)‖ < b * ‖1 + y‖ := by
    rw [Caps.norm_lt_iff_normSq_lt hb0.le,
      Caps.norm_lt_iff_normSq_lt (mul_nonneg hb0.le hpos.le), mul_pow, Complex.sq_norm,
      e1, e2, e3]
    apply Caps.lt_iff_of_sub_eq_mul (m := 1 - b ^ 2) hb2
    ring
  rw [step1, hnorm, div_lt_div_iff₀ (mul_pos hpos hb2) hb2]
  apply Caps.lt_iff_of_sub_eq_mul (m := 2 * (1 - b ^ 2)) (by linarith)
  ring

/-- A point of the disk with centre `(1+b²)/(1-b²)` and radius `2b/(1-b²)` (`0 < b < 1`) is not
`-1`, the pole of the Cayley map. -/
theorem Caps.one_add_ne_zero_of_mem_image {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {t : ℂ}
    (ht : ‖t - (((1 + b ^ 2) / (1 - b ^ 2) : ℝ) : ℂ)‖ < 2 * b / (1 - b ^ 2)) : 1 + t ≠ 0 := by
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith
  intro h
  have ht1 : t = -1 := by linear_combination h
  have hc : 0 < (1 + b ^ 2) / (1 - b ^ 2) := by positivity
  have hn : ‖(-1 : ℂ) - (((1 + b ^ 2) / (1 - b ^ 2) : ℝ) : ℂ)‖ = 1 + (1 + b ^ 2) / (1 - b ^ 2) := by
    rw [show (-1 : ℂ) - (((1 + b ^ 2) / (1 - b ^ 2) : ℝ) : ℂ)
        = -(((1 + (1 + b ^ 2) / (1 - b ^ 2) : ℝ)) : ℂ) by push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [ht1, hn] at ht
  have hlt : 2 * b / (1 - b ^ 2) < (1 + b ^ 2) / (1 - b ^ 2) := by
    rw [div_lt_div_iff_of_pos_right hb2]; nlinarith
  linarith

/-- "Its image in the `t`-plane has center `(1 + b²)/(1 - b²)` and radius `2b/(1 - b²)`"
(Sec. S4), as an equality of sets: the Cayley map `y ↦ (1 - y)/(1 + y)` maps the disk `|y| < b`
(`0 < b < 1`) *onto* the round disk with that centre and radius. -/
theorem cayley_image_ball {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    (fun y : ℂ => (1 - y) / (1 + y)) '' Metric.ball 0 b
      = Metric.ball (((1 + b ^ 2) / (1 - b ^ 2) : ℝ) : ℂ) (2 * b / (1 - b ^ 2)) := by
  ext t
  simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, Complex.dist_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (cayley_disk_image hb0 hb1 y
      (Caps.one_add_ne_zero_of_norm_lt_one (hy.trans hb1))).mp hy
  · intro ht
    obtain ⟨h1, h2⟩ := Caps.cayley_involutive (Caps.one_add_ne_zero_of_mem_image hb0 hb1 ht)
    refine ⟨(1 - t) / (1 + t), ?_, h2⟩
    rw [cayley_disk_image hb0 hb1 _ h1, h2]
    exact ht

/-! ### Centre, radius and the rescaled radius `s_*` -/

/-- The centre `(1 + b²)/(1 - b²)`, `b = tan(π/24)`, of the image disk in the `t`-plane. -/
noncomputable def capCenter : ℝ := (1 + bStar ^ 2) / (1 - bStar ^ 2)

/-- The radius `2b/(1 - b²)`, `b = tan(π/24)`, of the image disk in the `t`-plane. -/
noncomputable def capRadius : ℝ := 2 * bStar / (1 - bStar ^ 2)

/-- common radius after rescaling the centres to the cube roots of unity:
`s_* = 2b/(1 + b²)` with `b = tan(π/24)` (Sec. S4). -/
noncomputable def sStar : ℝ := 2 * Real.tan (π / 24) / (1 + Real.tan (π / 24) ^ 2)

theorem sStar_eq_bStar : sStar = 2 * bStar / (1 + bStar ^ 2) := rfl

theorem one_sub_bStar_sq_pos : 0 < 1 - bStar ^ 2 := by
  nlinarith [bStar_pos, bStar_lt_one]

theorem capCenter_pos : 0 < capCenter := by
  have := one_sub_bStar_sq_pos
  unfold capCenter; positivity

theorem one_lt_capCenter : 1 < capCenter := by
  unfold capCenter
  rw [one_lt_div one_sub_bStar_sq_pos]
  nlinarith [bStar_pos]

theorem capRadius_pos : 0 < capRadius := by
  have := one_sub_bStar_sq_pos
  have := bStar_pos
  unfold capRadius; positivity

theorem capRadius_lt_capCenter : capRadius < capCenter := by
  unfold capRadius capCenter
  rw [div_lt_div_iff_of_pos_right one_sub_bStar_sq_pos]
  nlinarith [bStar_pos, bStar_lt_one]

/-- The point `t = 1` (i.e. `y = 0`) lies in the image disk: `c₀ - 1 < r₀`. -/
theorem capCenter_sub_one_lt_capRadius : capCenter - 1 < capRadius := by
  have h := one_sub_bStar_sq_pos
  have e : capCenter - 1 = 2 * bStar ^ 2 / (1 - bStar ^ 2) := by
    unfold capCenter; field_simp; ring
  rw [e, capRadius, div_lt_div_iff_of_pos_right h]
  nlinarith [bStar_pos, bStar_lt_one]

/-- "After rescaling the centers to the cube roots of unity, the common radius is
`s_* = 2b/(1 + b²)`": `s_*` is the radius `2b/(1 - b²)` divided by the centre
`(1 + b²)/(1 - b²)`, `b = tan(π/24)`. -/
theorem sStar_eq_ratio :
    sStar = (2 * Real.tan (π / 24) / (1 - Real.tan (π / 24) ^ 2)) /
      ((1 + Real.tan (π / 24) ^ 2) / (1 - Real.tan (π / 24) ^ 2)) := by
  have h := one_sub_bStar_sq_pos
  unfold bStar at h
  unfold sStar
  field_simp

/-- `sStar_eq_ratio` in terms of `capRadius` and `capCenter`. -/
theorem sStar_eq_capRadius_div_capCenter : sStar = capRadius / capCenter := sStar_eq_ratio

theorem capCenter_mul_sStar : capCenter * sStar = capRadius := by
  have := capCenter_pos
  rw [sStar_eq_capRadius_div_capCenter]; field_simp

/-- "the common radius is `s_* = 2b/(1 + b²) = sin(π/12)`" (Sec. S4). -/
theorem sStar_eq_sin : sStar = Real.sin (π / 12) := by
  have hc : Real.cos (π / 24) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  rw [sStar, show π / 12 = 2 * (π / 24) by ring, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  field_simp
  rw [Real.cos_sq_add_sin_sq, mul_one]

/-- `s_*² = sin²(π/12) = (2 - √3)/4`. -/
theorem sStar_sq : sStar ^ 2 = (2 - √3) / 4 := by
  rw [sStar_eq_sin, Real.sin_sq_eq_half_sub, show 2 * (π / 12) = π / 6 by ring,
    Real.cos_pi_div_six]
  ring

theorem sStar_pos : 0 < sStar := by
  rw [sStar_eq_sin]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- `s_* < √3/2`: the three disks of radius `s_*` centred at the cube roots of unity (mutual
distance `√3`) are disjoint, see `three_round_disks_disjoint`. -/
theorem sStar_lt : sStar < √3 / 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : (0 : ℝ) < √3 := by positivity
  have := sStar_sq
  have := sStar_pos
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith

/-! ### The cube roots of unity -/

namespace Caps

theorem omega_pow_three : ω ^ 3 = 1 := by
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast; ring

theorem omega_eq : ω = Complex.exp (((2 * π / 3 : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

theorem norm_omega : ‖ω‖ = 1 := by
  rw [omega_eq, Complex.norm_exp_ofReal_mul_I]

theorem omega_re : (ω).re = -1 / 2 := by
  rw [omega_eq, Complex.exp_ofReal_mul_I_re, show 2 * π / 3 = π - π / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

theorem omega_im : (ω).im = √3 / 2 := by
  rw [omega_eq, Complex.exp_ofReal_mul_I_im, show 2 * π / 3 = π - π / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

theorem norm_omega_pow (k : ℕ) : ‖ω ^ k‖ = 1 := by
  rw [norm_pow, norm_omega, one_pow]

theorem omega_pow_pow_three (k : ℕ) : (ω ^ k) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm k 3, pow_mul, omega_pow_three, one_pow]

theorem omega_pow_ne_zero (k : ℕ) : ω ^ k ≠ 0 := by
  intro h
  have := norm_omega_pow k
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- Two distinct cube roots of unity enclose the angle `2π/3`: `Re (ω^k conj(ω^j)) = -1/2`. -/
theorem omega_pow_mul_conj_re {j k : Fin 3} (hjk : j ≠ k) :
    (ω ^ (k : ℕ) * conj (ω ^ (j : ℕ))).re = -1 / 2 := by
  have hre := omega_re
  have him := omega_im
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e2re : (ω ^ 2).re = -1 / 2 := by
    rw [pow_two, Complex.mul_re, hre, him]; nlinarith
  have e2im : (ω ^ 2).im = -(√3 / 2) := by
    rw [pow_two, Complex.mul_im, hre, him]; ring
  fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hjk
    | (simp only [pow_zero, pow_one, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, map_one, hre, him, e2re, e2im]
       nlinarith)

/-- Distinct cube roots of unity are at distance `√3`. -/
theorem dist_omega_pow {j k : Fin 3} (hjk : j ≠ k) :
    dist (ω ^ (j : ℕ)) (ω ^ (k : ℕ)) = √3 := by
  have h : ‖ω ^ (j : ℕ) - ω ^ (k : ℕ)‖ ^ 2 = 3 := by
    rw [Complex.sq_norm, Complex.normSq_sub, omega_pow_mul_conj_re hjk.symm,
      ← Complex.sq_norm, ← Complex.sq_norm, norm_omega_pow, norm_omega_pow]
    norm_num
  rw [Complex.dist_eq, ← Real.sqrt_sq (norm_nonneg _), h]

end Caps

/-! ### The three round disks -/

/-- The round disk `|t - 1| < s_*`, scaled by the centre `c₀ = (1+b²)/(1-b²)`, lies in the region
`|t³ - √2| < 1` (case `k = 0` of `three_round_disks_in_caps`). -/
theorem round_disk_in_cap {t : ℂ} (ht : ‖t - 1‖ < sStar) :
    ‖((capCenter : ℂ) * t) ^ 3 - (√2 : ℝ)‖ < 1 := by
  set s := (capCenter : ℂ) * t with hs
  have hc0 : 0 < capCenter := capCenter_pos
  have hsc : ‖s - (capCenter : ℂ)‖ < capRadius := by
    have : s - capCenter = capCenter * (t - 1) := by rw [hs]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    calc capCenter * ‖t - 1‖ < capCenter * sStar := by gcongr
      _ = capRadius := capCenter_mul_sStar
  have h1s : 1 + s ≠ 0 := Caps.one_add_ne_zero_of_mem_image bStar_pos bStar_lt_one hsc
  obtain ⟨h1y0, hys⟩ := Caps.cayley_involutive h1s
  have hyb : ‖(1 - s) / (1 + s)‖ < bStar := by
    rw [cayley_disk_image bStar_pos bStar_lt_one _ h1y0, hys]; exact hsc
  have := cap_contains_disk hyb
  rwa [hys] at this

/-- rotation by 2π/3 preserves the cap condition (`(ω t)³ = t³`); the three round disks
`|t - ω^k| < sStar` (after rescaling by the centre `c₀ = (1+b²)/(1-b²)`, `b = tan(π/24)`) lie in
the three caps.  Here `ω = exp(2πi/3)` and `capCenter = c₀`.  ("The other two caps contain its
rotations by `2π/3`.  After rescaling the centers to the cube roots of unity, the common radius
is `s_*`", Sec. S4.)  See `three_round_disks_in_cap_components` for the version with connected
components. -/
theorem three_round_disks_in_caps (k : Fin 3) {t : ℂ} (ht : ‖t - ω ^ (k : ℕ)‖ < sStar) :
    ‖((capCenter : ℂ) * t) ^ 3 - (√2 : ℝ)‖ < 1 := by
  set u := ω ^ (k : ℕ) with hu
  have hun : ‖u‖ = 1 := Caps.norm_omega_pow k
  have hu3 : u ^ 3 = 1 := Caps.omega_pow_pow_three k
  have hu0 : u ≠ 0 := Caps.omega_pow_ne_zero k
  have h1 : ‖t / u - 1‖ < sStar := by
    have : t / u - 1 = (t - u) / u := by field_simp
    rw [this, norm_div, hun, div_one]; exact ht
  have := round_disk_in_cap h1
  have e : ((capCenter : ℂ) * (t / u)) ^ 3 = ((capCenter : ℂ) * t) ^ 3 := by
    rw [mul_pow, div_pow, hu3, div_one, mul_pow]
  rwa [e] at this

/-- `three_round_disks_in_caps` for `k = 1`: the disk `|t - ω| < s_*`. -/
theorem round_disk_omega_in_cap {t : ℂ} (ht : ‖t - ω‖ < sStar) :
    ‖((capCenter : ℂ) * t) ^ 3 - (√2 : ℝ)‖ < 1 :=
  three_round_disks_in_caps 1 (t := t) (by simpa using ht)

/-- `three_round_disks_in_caps` for `k = 2`: the disk `|t - ω²| < s_*`. -/
theorem round_disk_omega_sq_in_cap {t : ℂ} (ht : ‖t - ω ^ 2‖ < sStar) :
    ‖((capCenter : ℂ) * t) ^ 3 - (√2 : ℝ)‖ < 1 :=
  three_round_disks_in_caps 2 (t := t) (by simpa using ht)

/-- The three round disks `|t - ω^k| < s_*` are pairwise disjoint (their centres are at mutual
distance `√3` and `s_* < √3/2`). -/
theorem three_round_disks_disjoint {j k : Fin 3} (hjk : j ≠ k) :
    Disjoint (Metric.ball (ω ^ (j : ℕ)) sStar) (Metric.ball (ω ^ (k : ℕ)) sStar) := by
  apply Metric.ball_disjoint_ball
  rw [Caps.dist_omega_pow hjk]
  linarith [sStar_lt]

/-! ### The caps as connected components -/

/-- The region `|t³ - √2| < 1` of the `t`-plane (the preimage of the excised disk
`|w - √2| < 1` under the cyclic cover `w = t³`, Sec. S3). -/
def capRegion : Set ℂ := {t : ℂ | ‖t ^ 3 - (√2 : ℝ)‖ < 1}

/-- The `k`-th cap: the connected component of `|t³ - √2| < 1` containing the cube root of unity
`ω^k` ("one cap is the component of `|t³ - √2| < 1` containing `t = 1`", Sec. S4). -/
noncomputable def cap (k : Fin 3) : Set ℂ :=
  connectedComponentIn capRegion (ω ^ (k : ℕ))

theorem mem_capRegion {t : ℂ} : t ∈ capRegion ↔ ‖t ^ 3 - (√2 : ℝ)‖ < 1 := Iff.rfl

/-- "one cap is the component of `|t³ - √2| < 1` containing `t = 1`". -/
theorem cap_zero : cap 0 = connectedComponentIn capRegion 1 := by
  simp [cap]

theorem cap_subset_capRegion (k : Fin 3) : cap k ⊆ capRegion :=
  connectedComponentIn_subset _ _

theorem cubeRoot_mem_capRegion (k : Fin 3) : ω ^ (k : ℕ) ∈ capRegion := by
  rw [mem_capRegion, Caps.omega_pow_pow_three]
  have h : (1 : ℂ) - ((√2 : ℝ) : ℂ) = -(((√2 - 1 : ℝ)) : ℂ) := by push_cast; ring
  rw [h, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [Caps.one_lt_sqrt_two])]
  linarith [Caps.sqrt_two_lt_two]

theorem cubeRoot_mem_cap (k : Fin 3) : ω ^ (k : ℕ) ∈ cap k :=
  mem_connectedComponentIn (cubeRoot_mem_capRegion k)

/-- The region `|t³ - √2| < 1` is invariant under multiplication by a cube root of unity. -/
theorem mul_mem_capRegion_iff {u : ℂ} (hu : u ^ 3 = 1) {t : ℂ} :
    u * t ∈ capRegion ↔ t ∈ capRegion := by
  rw [mem_capRegion, mem_capRegion, mul_pow, hu, one_mul]

/-- The disk of radius `2b/(1-b²)` about `c₀ ω^k` lies in the region `|t³ - √2| < 1`. -/
theorem ball_subset_capRegion (k : Fin 3) :
    Metric.ball ((capCenter : ℂ) * ω ^ (k : ℕ)) capRadius ⊆ capRegion := by
  intro z hz
  have hc0 : 0 < capCenter := capCenter_pos
  have hcC : (capCenter : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  have hzt : (capCenter : ℂ) * (z / capCenter) = z := by field_simp
  have ht : ‖z / (capCenter : ℂ) - ω ^ (k : ℕ)‖ < sStar := by
    have : z / (capCenter : ℂ) - ω ^ (k : ℕ)
        = (z - (capCenter : ℂ) * ω ^ (k : ℕ)) / capCenter := by field_simp
    rw [this, norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le, div_lt_iff₀ hc0,
      mul_comm sStar capCenter, capCenter_mul_sStar]
    exact hz
  have := three_round_disks_in_caps k ht
  rwa [hzt] at this

/-- "The other two caps contain its rotations by `2π/3`" (Sec. S4): the image disk, of centre
`c₀ = (1+b²)/(1-b²)` and radius `2b/(1-b²)`, rotated by `ω^k`, lies in the `k`-th cap, i.e. in
the connected component of `|t³ - √2| < 1` containing `ω^k`. -/
theorem ball_subset_cap (k : Fin 3) :
    Metric.ball ((capCenter : ℂ) * ω ^ (k : ℕ)) capRadius ⊆ cap k := by
  refine (convex_ball _ _).isPreconnected.subset_connectedComponentIn ?_
    (ball_subset_capRegion k)
  rw [Metric.mem_ball, Complex.dist_eq]
  have h : ω ^ (k : ℕ) - (capCenter : ℂ) * ω ^ (k : ℕ)
      = -(((capCenter - 1 : ℝ) : ℂ) * ω ^ (k : ℕ)) := by push_cast; ring
  rw [h, norm_neg, norm_mul, Caps.norm_omega_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [one_lt_capCenter])]
  exact capCenter_sub_one_lt_capRadius

/-- "the disk `|y| < b` with `b = tan(π/24)` is contained in the cap" (Sec. S4), with the cap
understood as the connected component of `|t³ - √2| < 1` containing `t = 1`. -/
theorem cayley_image_disk_subset_cap :
    (fun y : ℂ => (1 - y) / (1 + y)) '' Metric.ball 0 bStar ⊆ cap 0 := by
  have h := ball_subset_cap 0
  rw [cayley_image_ball bStar_pos bStar_lt_one]
  simpa [capCenter, capRadius] using h

/-- The three round disks `|t - ω^k| < s_*`, scaled back by the centre `c₀`, lie in the three
caps (connected components): strengthening of `three_round_disks_in_caps`. -/
theorem three_round_disks_in_cap_components (k : Fin 3) {t : ℂ}
    (ht : ‖t - ω ^ (k : ℕ)‖ < sStar) : (capCenter : ℂ) * t ∈ cap k := by
  apply ball_subset_cap k
  have hc0 : 0 < capCenter := capCenter_pos
  rw [Metric.mem_ball, Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc0.le, ← capCenter_mul_sStar]
  gcongr

namespace Caps

/-- On the region `|t³ - √2| < 1` the real part of `t³` is positive, so `t` is not on the
imaginary axis; the same holds after a rotation by a cube root of unity. -/
theorem re_mul_conj_ne_zero {c t : ℂ} (hc : c ^ 3 = 1) (ht : t ∈ capRegion) :
    (t * conj c).re ≠ 0 := by
  intro h
  set v := t * conj c with hv
  have hv3 : v ^ 3 = t ^ 3 := by
    rw [hv, mul_pow, ← map_pow, hc, map_one, mul_one]
  have hre3 : (v ^ 3).re = 0 := by
    rw [show v ^ 3 = v * v * v by ring]
    simp [Complex.mul_re, Complex.mul_im, h]
  have hre : (t ^ 3 - ((√2 : ℝ) : ℂ)).re = -√2 := by
    rw [← hv3]; simp [hre3]
  have habs := Complex.abs_re_le_norm (t ^ 3 - ((√2 : ℝ) : ℂ))
  rw [hre, abs_neg, abs_of_pos (by positivity)] at habs
  have := mem_capRegion.mp ht
  linarith [one_lt_sqrt_two]

theorem continuous_re_mul_conj (c : ℂ) : Continuous fun z : ℂ => (z * conj c).re :=
  Complex.continuous_re.comp (continuous_id.mul continuous_const)

/-- The sign of `Re (t conj c)` is constant on each connected component of the region. -/
theorem re_mul_conj_pos_of_mem {c p t : ℂ} (hc : c ^ 3 = 1)
    (ht : t ∈ connectedComponentIn capRegion p) (hp : 0 < (p * conj c).re) :
    0 < (t * conj c).re := by
  have hpF : p ∈ capRegion := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at ht
    exact ht
  have hC : IsPreconnected (connectedComponentIn capRegion p) :=
    isPreconnected_connectedComponentIn
  have hpC : p ∈ connectedComponentIn capRegion p := mem_connectedComponentIn hpF
  by_contra hneg
  rw [not_lt] at hneg
  obtain ⟨z, hz, hz0⟩ :=
    hC.intermediate_value ht hpC (continuous_re_mul_conj c).continuousOn ⟨hneg, hp.le⟩
  exact re_mul_conj_ne_zero hc (connectedComponentIn_subset _ _ hz) hz0

theorem re_mul_conj_neg_of_mem {c p t : ℂ} (hc : c ^ 3 = 1)
    (ht : t ∈ connectedComponentIn capRegion p) (hp : (p * conj c).re < 0) :
    (t * conj c).re < 0 := by
  have hpF : p ∈ capRegion := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at ht
    exact ht
  have hC : IsPreconnected (connectedComponentIn capRegion p) :=
    isPreconnected_connectedComponentIn
  have hpC : p ∈ connectedComponentIn capRegion p := mem_connectedComponentIn hpF
  by_contra hneg
  rw [not_lt] at hneg
  obtain ⟨z, hz, hz0⟩ :=
    hC.intermediate_value hpC ht (continuous_re_mul_conj c).continuousOn ⟨hp.le, hneg⟩
  exact re_mul_conj_ne_zero hc (connectedComponentIn_subset _ _ hz) hz0

end Caps

/-- The `k`-th cap lies in the open half plane `Re (t conj(ω^k)) > 0`, i.e. within angle `π/2`
of the direction `ω^k`. -/
theorem re_mul_conj_pos_of_mem_cap {k : Fin 3} {t : ℂ} (ht : t ∈ cap k) :
    0 < (t * conj (ω ^ (k : ℕ))).re := by
  refine Caps.re_mul_conj_pos_of_mem (Caps.omega_pow_pow_three k) ht ?_
  rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, Caps.norm_omega_pow]
  norm_num

/-- The three caps are pairwise disjoint: they are three *different* connected components of
`|t³ - √2| < 1` ("excising the disk removes three simply connected caps", Sec. S3). -/
theorem cap_disjoint {j k : Fin 3} (hjk : j ≠ k) : Disjoint (cap j) (cap k) := by
  rw [Set.disjoint_left]
  intro t htj htk
  have h1 : 0 < (t * conj (ω ^ (j : ℕ))).re := re_mul_conj_pos_of_mem_cap htj
  have h2 : (t * conj (ω ^ (j : ℕ))).re < 0 := by
    refine Caps.re_mul_conj_neg_of_mem (Caps.omega_pow_pow_three j) htk ?_
    rw [Caps.omega_pow_mul_conj_re hjk]
    norm_num
  linarith

/-- The caps are rotations of each other by multiples of `2π/3`: `cap k = ω^k · cap 0`
("The other two caps contain its rotations by `2π/3`", Sec. S4). -/
theorem cap_rotate (k : Fin 3) : (fun t : ℂ => ω ^ (k : ℕ) * t) '' cap 0 = cap k := by
  have hu0 : ω ^ (k : ℕ) ≠ 0 := Caps.omega_pow_ne_zero k
  have hu3 : (ω ^ (k : ℕ)) ^ 3 = 1 := Caps.omega_pow_pow_three k
  have himg : (Homeomorph.mulLeft₀ (ω ^ (k : ℕ)) hu0) '' capRegion = capRegion := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (mul_mem_capRegion_iff hu3).mpr ht
    · intro hz
      refine ⟨(ω ^ (k : ℕ))⁻¹ * z, ?_, ?_⟩
      · rw [← mul_mem_capRegion_iff hu3, mul_inv_cancel_left₀ hu0]
        exact hz
      · exact mul_inv_cancel_left₀ hu0 z
  have h1 : (1 : ℂ) ∈ capRegion := by simpa using cubeRoot_mem_capRegion 0
  have h := (Homeomorph.mulLeft₀ (ω ^ (k : ℕ)) hu0).image_connectedComponentIn h1
  rw [himg] at h
  rw [cap_zero]
  simpa [cap] using h

/-- Each cap is connected (it is a connected component containing `ω^k`). -/
theorem isConnected_cap (k : Fin 3) : IsConnected (cap k) :=
  isConnected_connectedComponentIn_iff.mpr (cubeRoot_mem_capRegion k)

theorem Caps.isPrimitiveRoot_omega : IsPrimitiveRoot ω 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  rwa [Nat.cast_ofNat] at h

/-- There are exactly three caps: the region `|t³ - √2| < 1` is the union of the three connected
components `cap k` ("On the cyclic cover `w = t³`, excising the disk removes three simply
connected caps", Sec. S3).  Together with `cap_disjoint` this says that `capRegion` is the
disjoint union of the three caps. -/
theorem capRegion_eq_iUnion_cap : capRegion = ⋃ k : Fin 3, cap k := by
  apply Set.Subset.antisymm
  · intro t ht
    -- the disk `|w - √2| < 1` and the principal cube root on it
    have hDslit : Metric.ball (((√2 : ℝ)) : ℂ) 1 ⊆ Complex.slitPlane := by
      intro w hw
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      rw [Complex.mem_slitPlane_iff]
      left
      have h1 := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hw)).1
      rw [Complex.sub_re, Complex.ofReal_re] at h1
      linarith [Caps.one_lt_sqrt_two]
    have hr3 : ∀ w : ℂ, (w ^ (((3 : ℕ) : ℂ)⁻¹)) ^ 3 = w := fun w =>
      Complex.cpow_nat_inv_pow w (by norm_num)
    have hrcont : ContinuousOn (fun w : ℂ => w ^ (((3 : ℕ) : ℂ)⁻¹))
        (Metric.ball (((√2 : ℝ)) : ℂ) 1) := fun w hw =>
      (continuousAt_cpow_const (hDslit hw)).continuousWithinAt
    have hw : t ^ 3 ∈ Metric.ball (((√2 : ℝ)) : ℂ) 1 := by
      rw [Metric.mem_ball, Complex.dist_eq]; exact ht
    have ht3 : t ^ 3 ≠ 0 := by
      intro h
      have h0 := mem_capRegion.mp ht
      rw [h, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at h0
      linarith [Caps.one_lt_sqrt_two]
    have hr0 : (t ^ 3) ^ (((3 : ℕ) : ℂ)⁻¹) ≠ 0 := by
      intro h
      have := hr3 (t ^ 3)
      rw [h] at this
      exact ht3 (by rw [← this]; ring)
    have hq : (t / (t ^ 3) ^ (((3 : ℕ) : ℂ)⁻¹)) ^ 3 = 1 := by
      rw [div_pow, hr3, div_self ht3]
    obtain ⟨i, hi, hi'⟩ := Caps.isPrimitiveRoot_omega.eq_pow_of_pow_eq_one hq
    have hS : IsPreconnected ((fun w : ℂ => ω ^ i * w ^ (((3 : ℕ) : ℂ)⁻¹)) ''
        Metric.ball (((√2 : ℝ)) : ℂ) 1) :=
      (convex_ball _ _).isPreconnected.image _ (continuousOn_const.mul hrcont)
    have hsub : (fun w : ℂ => ω ^ i * w ^ (((3 : ℕ) : ℂ)⁻¹)) ''
        Metric.ball (((√2 : ℝ)) : ℂ) 1 ⊆ capRegion := by
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_capRegion, mul_pow, Caps.omega_pow_pow_three, one_mul, hr3]
      rwa [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : ω ^ i ∈ (fun w : ℂ => ω ^ i * w ^ (((3 : ℕ) : ℂ)⁻¹)) ''
        Metric.ball (((√2 : ℝ)) : ℂ) 1 := by
      refine ⟨1, ?_, by simp⟩
      have := cubeRoot_mem_capRegion 0
      rw [mem_capRegion, Caps.omega_pow_pow_three] at this
      rwa [Metric.mem_ball, Complex.dist_eq]
    have htS : t ∈ (fun w : ℂ => ω ^ i * w ^ (((3 : ℕ) : ℂ)⁻¹)) ''
        Metric.ball (((√2 : ℝ)) : ℂ) 1 := by
      refine ⟨t ^ 3, hw, ?_⟩
      show ω ^ i * (t ^ 3) ^ (((3 : ℕ) : ℂ)⁻¹) = t
      rw [hi', div_mul_cancel₀ _ hr0]
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hS.subset_connectedComponentIn h1 hsub htS⟩
  · exact Set.iUnion_subset cap_subset_capRegion

/-! ### Complex conjugation: the reflection `t ↦ conj t` of Sec. S3

"The other reflection, `t ↦ conj t`, preserves the disk containing `t = 1` and interchanges the
other two" (Sec. S3), for the caps themselves (the connected components `cap k` of
`|t³ - √2| < 1`), not only for the round disks inscribed in them. -/

/-- Complex conjugation preserves the region `|t³ - √2| < 1`, because
`conj(t)³ - √2 = conj(t³ - √2)`. -/
theorem conj_mem_capRegion_iff {t : ℂ} : conj t ∈ capRegion ↔ t ∈ capRegion := by
  have h : conj t ^ 3 - ((√2 : ℝ) : ℂ) = conj (t ^ 3 - ((√2 : ℝ) : ℂ)) := by
    rw [map_sub, map_pow, Complex.conj_ofReal]
  rw [mem_capRegion, mem_capRegion, h, Complex.norm_conj]

/-- Complex conjugation maps the region `|t³ - √2| < 1` onto itself. -/
theorem conj_image_capRegion : (fun t : ℂ => conj t) '' capRegion = capRegion := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact conj_mem_capRegion_iff.mpr ht
  · intro hz
    exact ⟨conj z, conj_mem_capRegion_iff.mpr hz, Complex.conj_conj z⟩

namespace Caps

/-- `conj ω = ω²` for `ω = e^{2πi/3}`. -/
theorem conj_omega : conj ω = ω ^ 2 := by
  have h0 : ω ≠ 0 := Complex.exp_ne_zero _
  have h1 : ω * conj ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omega]; norm_num
  have h3 : ω * ω ^ 2 = 1 := by rw [← pow_succ', omega_pow_three]
  exact mul_left_cancel₀ h0 (h1.trans h3.symm)

/-- Complex conjugation permutes the cube roots of unity: `conj (ω^k) = ω^{-k}`, with `-k`
computed in `Fin 3` (so `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 1`). -/
theorem conj_omega_pow (k : Fin 3) : conj (ω ^ (k : ℕ)) = ω ^ ((-k : Fin 3) : ℕ) := by
  have h4 : (ω ^ 2) ^ 2 = ω := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, omega_pow_three, one_mul, pow_one]
  fin_cases k
  · simp
  · simpa using conj_omega
  · have : ((-(2 : Fin 3) : Fin 3) : ℕ) = 1 := by decide
    simp only [map_pow, conj_omega]
    show (ω ^ 2) ^ 2 = ω ^ ((-(2 : Fin 3) : Fin 3) : ℕ)
    rw [this, pow_one, h4]

end Caps

/-- **The reflection `t ↦ conj t` permutes the caps**: it maps `cap k` *onto* `cap (-k)`, with
`-k` computed in `Fin 3` (`0 ↦ 0`, `1 ↦ 2`, `2 ↦ 1`).  Indeed conjugation is a homeomorphism of
the plane preserving the region `|t³ - √2| < 1` (`conj_image_capRegion`), so it maps the
connected component of `ω^k` onto the connected component of `conj (ω^k) = ω^{-k}`.  The three
cases are `cap_conj_zero`, `cap_conj_one`, `cap_conj_two`; see `conj_caps` for the sentence of
Sec. S3. -/
theorem cap_conj (k : Fin 3) : (fun t : ℂ => conj t) '' cap k = cap (-k) := by
  have h := Complex.conjLIE.toHomeomorph.image_connectedComponentIn (cubeRoot_mem_capRegion k)
  have himg : Complex.conjLIE.toHomeomorph '' capRegion = capRegion := conj_image_capRegion
  have hpt : Complex.conjLIE.toHomeomorph (ω ^ (k : ℕ)) = ω ^ ((-k : Fin 3) : ℕ) :=
    Caps.conj_omega_pow k
  rw [himg, hpt] at h
  exact h

/-- Complex conjugation "preserves the disk containing `t = 1`" (Sec. S3): it maps the cap
`cap 0` (the component of `|t³ - √2| < 1` containing `t = 1`, see `cap_zero`) onto itself. -/
theorem cap_conj_zero : (fun t : ℂ => conj t) '' cap 0 = cap 0 := by
  simpa using cap_conj 0

/-- Complex conjugation "interchanges the other two" caps (Sec. S3): it maps `cap 1` (the
component containing `ω`) onto `cap 2` (the component containing `ω²`). -/
theorem cap_conj_one : (fun t : ℂ => conj t) '' cap 1 = cap 2 := cap_conj 1

/-- Complex conjugation "interchanges the other two" caps (Sec. S3): it maps `cap 2` (the
component containing `ω²`) onto `cap 1` (the component containing `ω`). -/
theorem cap_conj_two : (fun t : ℂ => conj t) '' cap 2 = cap 1 := cap_conj 2

/-- Pointwise form of `cap_conj`: `conj t ∈ cap k ↔ t ∈ cap (-k)`. -/
theorem conj_mem_cap_iff {k : Fin 3} {t : ℂ} : conj t ∈ cap k ↔ t ∈ cap (-k) := by
  rw [← cap_conj k]
  constructor
  · intro ht
    exact ⟨conj t, ht, Complex.conj_conj t⟩
  · rintro ⟨s, hs, rfl⟩
    rwa [Complex.conj_conj]

/-- **"The other reflection, `t ↦ conj t`, preserves the disk containing `t = 1` and
interchanges the other two"** (Sec. S3), for the three caps of `|t³ - √2| < 1`: complex
conjugation maps the region onto itself, maps the cap containing `t = 1` onto itself, and
exchanges the caps containing `ω` and `ω²`. -/
theorem conj_caps :
    (fun t : ℂ => conj t) '' capRegion = capRegion ∧
      (1 : ℂ) ∈ cap 0 ∧
      (fun t : ℂ => conj t) '' cap 0 = cap 0 ∧
      (fun t : ℂ => conj t) '' cap 1 = cap 2 ∧
      (fun t : ℂ => conj t) '' cap 2 = cap 1 :=
  ⟨conj_image_capRegion, by simpa using cubeRoot_mem_cap 0, cap_conj_zero, cap_conj_one,
    cap_conj_two⟩

/-- The round disks of Sec. S4 inscribed in the caps (centre `c₀ ω^k`, radius `2b/(1-b²)`, see
`ball_subset_cap`) are permuted by complex conjugation in the same way as the caps. -/
theorem conj_image_ball (k : Fin 3) :
    (fun t : ℂ => conj t) '' Metric.ball ((capCenter : ℂ) * ω ^ (k : ℕ)) capRadius
      = Metric.ball ((capCenter : ℂ) * ω ^ ((-k : Fin 3) : ℕ)) capRadius := by
  have h := Complex.conjLIE.toIsometryEquiv.image_ball ((capCenter : ℂ) * ω ^ (k : ℕ)) capRadius
  have hpt : Complex.conjLIE.toIsometryEquiv ((capCenter : ℂ) * ω ^ (k : ℕ))
      = (capCenter : ℂ) * ω ^ ((-k : Fin 3) : ℕ) := by
    show conj ((capCenter : ℂ) * ω ^ (k : ℕ)) = _
    rw [map_mul, Complex.conj_ofReal, Caps.conj_omega_pow]
  rw [hpt] at h
  exact h

end ImpurityBound.Geometry

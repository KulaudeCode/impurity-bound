import Mathlib
import ImpurityBound.Hilbert.Diagonal

/-!
# Hilbert-space constructions for the free-boson consistency model (module X2)

This file belongs to the *consistency model* of the formalization of

> *Bulk Entanglement Bounds Quantum Impurity Entropy from Below*.

The theorems of the development are statements about arbitrary inhabitants of the hypothesis
structures `BulkCFT` and `BoundaryFlow` of `ImpurityBound.Core.Setup`.  To show that these
hypotheses are jointly satisfiable with `c = 1` and a non-degenerate closed-channel state
(`ImpurityBound.Model.FreeBoson`, module X3), one needs concrete Hilbert-space data satisfying the
operator-theoretic inputs of the paper.  This file constructs such data, generically in an index
type `S` of boundary-state labels with a distinguished vacuum label `s₀ : S` and dimensions
`d : S → ℝ` (`d s₀ = 0`).

**Caveat.**  Everything here is a *mathematical inhabitant*.  The operators `rot`, `conjOp` and
the amplitude `fakeP` are constructed for the purpose of satisfying the hypotheses; they are not
claimed to be the Möbius unitary, the reflection and the three-holed-sphere sewing amplitude of
an actual conformal field theory.

## Sentences/equations of the paper whose hypotheses are modelled here

* *"Let `P(v, w)` be the state on the outer circle when bulk states `v` and `w` are inserted in
  the holes.  Filling them with vacua leaves a disk, so we normalize `P(|0⟩, |0⟩) = |0⟩`"* and
  Eq. (14), `log ‖P‖_HS ≤ I⁽³⁾(1/2)` ("this bounds the amplitude for any three unit bulk
  states"): `fakeP`, `fakeP_vac`, `fakeP_bound` (fields `P`, `P_vac`, `P_bound` of `BulkCFT`,
  with `I⁽³⁾(1/2) := log (3 + M)`).
* *"Writing `Θ` for the antilinear reflection, `⟨ψ_u|P(Θv, w)⟩` is therefore a positive
  semidefinite form"* (paragraph of Eq. (15)): `conjOp` and `fakeP_rp`, `fakeP_rp_realVec`
  (fields `Θ`, `Θ_vac` of `BulkCFT` and `rp` of `BoundaryFlow`).
* *"Filling one hole with the vacuum leaves an annulus.  In suitable disk coordinates its
  transfer operator is `P(|0⟩, v) = U r^D v`"* (before Eq. (16)), in the form of Sec. S4,
  *"the transfer operator of the vacuum-filled annulus factors as `e^{-πD/3} U e^{-ℓD}`"*:
  `transferOp` and `fakeP_vac` (field `P_vac`; fields `U`, `U_vac` are `rot`, `rot_vac`).
* Eq. (S2), *"`⟨D⟩_{U†ψ_u} = λ⟨D⟩_{ψ_u}`"*: `rot_symm_energy`, `rot_symm_energy_realVec`
  (field `mobius` of `BoundaryFlow`).  In the model this is an exact algebraic identity: the
  partner states `(s, true)` carry the dimension `(2λ - 1) d s`, and `U†` distributes the weight
  of `(s, false)` equally over `(s, false)` and `(s, true)`, so that the mean dimension is
  multiplied by `(1 + (2λ - 1))/2 = λ`.
* Eq. (6), *"propagation across half the strip prepares the state `e^{-πuD}|B_β⟩`"*:
  `realVec` and `expNegD_realVec`, `hasSum_norm_sq_realVec` (the vectors `ψt` of `BoundaryFlow`
  and the closed-channel norm).

## Contents and Lean signatures

Generic complex Hilbert space `H`:

* `inner_map_map_of_antilinear (Θ : H →ₗᵢ⋆[ℂ] H) x y : ⟪Θ x, Θ y⟫ = ⟪y, x⟫`.
* `perp Ω v = v - ⟪Ω, v⟫ • Ω`, the component `v⊥` of `v` orthogonal to `Ω`.
* `fakeP (Ω : H) (Θ : H →ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) (M : ℝ) : H →ₗ[ℂ] H →ₗ[ℂ] H`,
  `fakeP Ω Θ A M v w = ⟪Ω,v⟫ • A w + ⟪Ω,w⟫ • A v - (⟪Ω,v⟫ * ⟪Ω,w⟫) • Ω + (M * ⟪Θ v⊥, w⊥⟫) • Ω`
  (`fakeP_apply`), with
  - `fakeP_vac : ‖Ω‖ = 1 → A Ω = Ω → fakeP Ω Θ A M Ω w = A w`;
  - `fakeP_bound : ‖Ω‖ = 1 → (∀ x, ‖A x‖ ≤ ‖x‖) → 0 ≤ M →
      ‖⟪φ, fakeP Ω Θ A M v w⟫‖ ≤ (3 + M) * ‖φ‖ * ‖v‖ * ‖w‖`;
  - `fakeP_rp`: if `Θ Ω = Ω`, `Θ ∘ Θ = id`, `A Ω = Ω`, `A ∘ Θ = Θ ∘ A`, `Θ ψ = ψ`,
    `⟪ψ, Ω⟫ = z > 0` and `‖A† ψ‖² ≤ M z²`, then `⟪ψ, fakeP Ω Θ A M (Θ v) v⟫` is a nonnegative
    real for every `v` (`inner_fakeP_reflect` is the explicit value
    `|a|² z + 2 Re (conj a ⟪A†ψ, v⊥⟫) + M z ‖v⊥‖²`, `a = ⟪Ω, v⟫`).
* `transferOp b Δ U s t = e^{-sD} U e^{-tD}` (`transferOp_apply`), with `transferOp_vac`,
  `norm_transferOp_apply_le`, `adjoint_transferOp_apply`, `norm_adjoint_transferOp_apply_le`.

The space `ℓ²(ι, ℂ) = lp (fun _ : ι => ℂ) 2` for an arbitrary index type `ι`:

* `stdBasis ι : HilbertBasis ι ℂ (lp (fun _ : ι => ℂ) 2)`, the standard Hilbert basis
  (`inner_stdBasis : ⟪stdBasis ι i, x⟫ = x i`);
* `conjOp ι : lp (fun _ : ι => ℂ) 2 →ₗᵢ⋆[ℂ] lp (fun _ : ι => ℂ) 2`, pointwise complex
  conjugation: an antilinear isometry (by its type), involutive (`conjOp_conjOp`), fixing every
  basis vector (`conjOp_stdBasis`) and commuting with `e^{-sD}` (`conjOp_expNegD`) and with
  `transferOp` (`transferOp_conjOp`).

The doubled space `PairSpace S = lp (fun _ : S × Bool => ℂ) 2`:

* `dimPair s₀ d lam : S × Bool → ℝ`, `dimPair (s, false) = d s`, `dimPair (s₀, true) = 1`,
  `dimPair (s, true) = (2 lam - 1) d s` for `s ≠ s₀` (`dimPair_false`, `dimPair_true_vac`,
  `dimPair_true_of_ne`); `dimPair_vac`, `dimPair_nonneg`, `le_dimPair` (the gap).
* `rotAngle θ : PairSpace S ≃ₗᵢ[ℂ] PairSpace S`, the rotation by the angle `θ s` in the plane
  spanned by `(s, false)`, `(s, true)`; `rot s₀ = rotAngle (0 at s₀, π/4 elsewhere)`.
  `rot_vac`, `conjOp_rot`, `conjOp_rot_symm`, and the energy law `rot_symm_energy`:
  for `x` with `x (s, true) = 0` for all `s` and summable energy,
  `HasSum (fun i => dimPair i * ‖⟪stdBasis i, rot.symm x⟫‖²)
    (lam * ∑' i, dimPair i * ‖⟪stdBasis i, x⟫‖²)`.
* `realVec c : PairSpace S` for `c : S → ℝ`: coordinates `c s` at `(s, false)` and `0` at
  `(s, true)` (junk value `0` if `c` is not square summable), with `conjOp_realVec`,
  `hasSum_norm_sq_realVec`, `norm_realVec_le`, `expNegD_realVec`, `hasSum_energy_realVec`,
  `tsum_energy_realVec`, `rot_symm_energy_realVec` and the assembled `fakeP_rp_realVec`;
  `summable_exp_sq`, `summable_mul_exp_sq` give square summability and finite energy of the
  coefficient families `c s = e^{-a d(s)}`.

## How module X3 uses this file

With `Ω = stdBasis (S × Bool) (s₀, false)`, `Δ = dimPair s₀ d lam`, `Θ = conjOp (S × Bool)`,
`U = rot s₀`, `A = transferOp (stdBasis (S × Bool)) Δ U (π/3) ℓ`, `P = fakeP Ω Θ A M` and
`ψt u = realVec (fun s => e^{-πu d(s)})`:

| field | lemma |
|---|---|
| `Δ_vac`, `gap_le` | `dimPair_vac`, `le_dimPair` |
| `Θ_vac`, `U_vac` | `conjOp_stdBasis`, `rot_vac` |
| `P_bound` (with `I3 = log (3 + M)`) | `fakeP_bound`, `norm_transferOp_apply_le` |
| `P_vac` | `fakeP_vac`, `transferOp_vac` (`transferOp_apply` is `rfl`) |
| `ψt_semigroup` | `expNegD_realVec` |
| `open_closed` | `norm_sq_realVec` |
| `rp` | `fakeP_rp_realVec`, `norm_realVec_le` |
| `mobius` | `rot_symm_energy_realVec`, `summable_mul_exp_sq` |

## Deviations from the blueprint (all are generalisations; the listed forms follow trivially)

* `stdBasis` and `conjOp` are defined for an arbitrary index type `ι` (explicit argument), not
  only for `S × Bool`.
* `rot` is obtained from the more general `rotAngle`.
* `fakeP_rp` does not assume that the adjoint of `A` commutes with `Θ`: this follows from the
  commutation of `A` with the antilinear isometric involution `Θ`
  (`adjoint_comm_of_antilinear_involution`).  It does not need `‖Ω‖ = 1` either.
* The energy law `rot_symm_energy` needs neither `1 ≤ lam` nor `0 ≤ d`, only `d s₀ = 0`.
* `transferOp`, `realVec` and their lemmas are additions meant to let module X3 fill the fields
  `P`, `P_bound`, `P_vac`, `U`, `U_vac`, `Θ`, `Θ_vac` of `BulkCFT` and `ψt_semigroup`,
  `open_closed`, `rp`, `mobius` of `BoundaryFlow` directly.
-/

open scoped InnerProductSpace ComplexConjugate

namespace ImpurityBound.Model.FreeBoson

/-! ## Generic Hilbert-space lemmas -/

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Antilinear isometries -/

/-- An antilinear isometry conjugates inner products: `⟨Θx|Θy⟩ = ⟨y|x⟩` (polarization). -/
theorem inner_map_map_of_antilinear (Θ : H →ₗᵢ⋆[ℂ] H) (x y : H) :
    ⟪Θ x, Θ y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have h1 : ‖Θ x + Θ y‖ = ‖x + y‖ := by rw [← map_add, Θ.norm_map]
  have h2 : ‖Θ x - Θ y‖ = ‖x - y‖ := by rw [← map_sub, Θ.norm_map]
  have h3 : ‖Θ x - (RCLike.I : ℂ) • Θ y‖ = ‖x + (RCLike.I : ℂ) • y‖ := by
    have : Θ (x + (RCLike.I : ℂ) • y) = Θ x - (RCLike.I : ℂ) • Θ y := by
      rw [map_add, Θ.map_smulₛₗ]
      simp [sub_eq_add_neg]
    rw [← this, Θ.norm_map]
  have h4 : ‖Θ x + (RCLike.I : ℂ) • Θ y‖ = ‖x - (RCLike.I : ℂ) • y‖ := by
    have : Θ (x - (RCLike.I : ℂ) • y) = Θ x + (RCLike.I : ℂ) • Θ y := by
      rw [map_sub, Θ.map_smulₛₗ]
      simp [sub_eq_add_neg]
    rw [← this, Θ.norm_map]
  rw [← inner_conj_symm y x, inner_eq_sum_norm_sq_div_four (Θ x) (Θ y),
    inner_eq_sum_norm_sq_div_four x y, h1, h2, h3, h4]
  have h5 : (starRingEnd ℂ) (4 : ℂ) = 4 := map_ofNat _ 4
  simp only [map_div₀, map_add, map_sub, map_mul, map_pow, h5]
  simp
  ring

/-- For an antilinear isometric involution, `⟨Θx|y⟩ = ⟨Θy|x⟩`. -/
theorem inner_antilinear_involution (Θ : H →ₗᵢ⋆[ℂ] H) (hΘΘ : ∀ x, Θ (Θ x) = x) (x y : H) :
    ⟪Θ x, y⟫_ℂ = ⟪Θ y, x⟫_ℂ := by
  conv_lhs => rw [← hΘΘ y]
  rw [inner_map_map_of_antilinear]

/-- If a bounded operator commutes with an antilinear isometric involution `Θ`, then so does its
adjoint.  (This is why `fakeP_rp` only assumes that `A` commutes with `Θ`.) -/
theorem adjoint_comm_of_antilinear_involution [CompleteSpace H] (Θ : H →ₗᵢ⋆[ℂ] H)
    (hΘΘ : ∀ x, Θ (Θ x) = x) {A : H →L[ℂ] H} (hAΘ : ∀ x, A (Θ x) = Θ (A x)) (x : H) :
    ContinuousLinearMap.adjoint A (Θ x) = Θ (ContinuousLinearMap.adjoint A x) := by
  refine ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_antilinear_involution Θ hΘΘ x (A y), ← hAΘ,
    ← ContinuousLinearMap.adjoint_inner_right, ← inner_antilinear_involution Θ hΘΘ]

/-! ### The component orthogonal to the vacuum -/

/-- The component of `v` orthogonal to `Ω`: `v⊥ = v - ⟨Ω|v⟩ Ω` (for a unit vector `Ω`). -/
noncomputable def perp (Ω v : H) : H := v - ⟪Ω, v⟫_ℂ • Ω

/-- `v ↦ v⊥` is additive. -/
theorem perp_add (Ω v w : H) : perp Ω (v + w) = perp Ω v + perp Ω w := by
  simp only [perp, inner_add_right, add_smul]
  abel

/-- `v ↦ v⊥` is homogeneous. -/
theorem perp_smul (Ω : H) (c : ℂ) (v : H) : perp Ω (c • v) = c • perp Ω v := by
  simp only [perp, inner_smul_right, smul_sub, mul_smul]

/-- `Ω⊥ = 0` for a unit vector `Ω`. -/
theorem perp_self {Ω : H} (hΩ : ‖Ω‖ = 1) : perp Ω Ω = 0 := by
  rw [perp, inner_self_eq_norm_sq_to_K, hΩ]
  simp

/-- `v⊥` is orthogonal to `Ω`. -/
theorem inner_perp_right {Ω : H} (hΩ : ‖Ω‖ = 1) (v : H) : ⟪Ω, perp Ω v⟫_ℂ = 0 := by
  rw [perp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
  simp

/-- `v⊥` is orthogonal to `Ω`. -/
theorem inner_perp_left {Ω : H} (hΩ : ‖Ω‖ = 1) (v : H) : ⟪perp Ω v, Ω⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_perp_right hΩ, map_zero]

/-- Pythagoras: `‖v⊥‖² = ‖v‖² - |⟨Ω|v⟩|²`. -/
theorem norm_sq_perp {Ω : H} (hΩ : ‖Ω‖ = 1) (v : H) :
    ‖perp Ω v‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2 := by
  rw [perp, @norm_sub_sq ℂ, inner_smul_right, norm_smul, hΩ, mul_one, ← inner_conj_symm v Ω,
    Complex.mul_conj]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  ring

/-- `‖v⊥‖ ≤ ‖v‖`. -/
theorem norm_perp_le {Ω : H} (hΩ : ‖Ω‖ = 1) (v : H) : ‖perp Ω v‖ ≤ ‖v‖ := by
  have h := norm_sq_perp hΩ v
  have h2 : ‖perp Ω v‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖⟪Ω, v⟫_ℂ‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- `(Θ v)⊥ = Θ (v⊥)` for an antilinear isometry `Θ` fixing `Ω`. -/
theorem perp_antilinear {Ω : H} (Θ : H →ₗᵢ⋆[ℂ] H) (hΘΩ : Θ Ω = Ω) (v : H) :
    perp Ω (Θ v) = Θ (perp Ω v) := by
  have h : ⟪Ω, Θ v⟫_ℂ = conj ⟪Ω, v⟫_ℂ := by
    conv_lhs => rw [← hΘΩ]
    rw [inner_map_map_of_antilinear, inner_conj_symm]
  rw [perp, perp, map_sub, Θ.map_smulₛₗ, hΘΩ, h]

/-! ### The model amplitude `fakeP` -/

/-- The model "three-holed-sphere amplitude": for a unit vector `Ω` (the vacuum), an antilinear
isometry `Θ` (the reflection), a bounded operator `A` (the transfer operator of the vacuum-filled
annulus) and a constant `M`,

`fakeP Ω Θ A M v w = ⟨Ω|v⟩ A w + ⟨Ω|w⟩ A v - ⟨Ω|v⟩⟨Ω|w⟩ Ω + M ⟨Θ v⊥|w⊥⟩ Ω`,

with `v⊥ = v - ⟨Ω|v⟩ Ω`.  It is bilinear (`⟨Θ v⊥|w⊥⟩` is linear in `v` because `Θ` is
antilinear).  This is a mathematical inhabitant of the hypotheses on `P` in `BulkCFT`; it is not
claimed to be the sewing amplitude of a conformal field theory. -/
noncomputable def fakeP (Ω : H) (Θ : H →ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) (M : ℝ) :
    H →ₗ[ℂ] H →ₗ[ℂ] H :=
  LinearMap.mk₂ ℂ
    (fun v w => ⟪Ω, v⟫_ℂ • A w + ⟪Ω, w⟫_ℂ • A v - (⟪Ω, v⟫_ℂ * ⟪Ω, w⟫_ℂ) • Ω
      + ((M : ℂ) * ⟪Θ (perp Ω v), perp Ω w⟫_ℂ) • Ω)
    (fun v₁ v₂ w => by
      simp only [inner_add_right, perp_add, map_add, inner_add_left, add_smul, smul_add,
        add_mul, mul_add]
      abel)
    (fun c v w => by
      simp only [inner_smul_right, perp_smul, map_smul, Θ.map_smulₛₗ, inner_smul_left,
        RingHomCompTriple.comp_apply, RingHom.id_apply, smul_add, smul_sub, smul_smul]
      congr 2 <;> ring_nf)
    (fun v w₁ w₂ => by
      simp only [inner_add_right, perp_add, map_add, add_smul, smul_add, mul_add]
      abel)
    (fun c v w => by
      simp only [inner_smul_right, perp_smul, map_smul, smul_add, smul_sub, smul_smul]
      congr 2 <;> ring_nf)

/-- The defining formula of `fakeP`. -/
theorem fakeP_apply (Ω : H) (Θ : H →ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) (M : ℝ) (v w : H) :
    fakeP Ω Θ A M v w = ⟪Ω, v⟫_ℂ • A w + ⟪Ω, w⟫_ℂ • A v - (⟪Ω, v⟫_ℂ * ⟪Ω, w⟫_ℂ) • Ω
      + ((M : ℂ) * ⟪Θ (perp Ω v), perp Ω w⟫_ℂ) • Ω := rfl

/-- The model amplitude is symmetric under the exchange of the two holes when `Θ` is an
involution. -/
theorem fakeP_comm (Ω : H) {Θ : H →ₗᵢ⋆[ℂ] H} (hΘΘ : ∀ x, Θ (Θ x) = x) (A : H →L[ℂ] H) (M : ℝ)
    (v w : H) : fakeP Ω Θ A M v w = fakeP Ω Θ A M w v := by
  rw [fakeP_apply, fakeP_apply, inner_antilinear_involution Θ hΘΘ (perp Ω v) (perp Ω w),
    mul_comm ⟪Ω, v⟫_ℂ ⟪Ω, w⟫_ℂ, add_comm (⟪Ω, v⟫_ℂ • A w)]

/-- Filling the first hole with the vacuum leaves the transfer operator: `P(Ω, w) = A w`
(the model's version of "its transfer operator is `P(|0⟩, v) = U r^D v`"). -/
theorem fakeP_vac {Ω : H} (hΩ : ‖Ω‖ = 1) (Θ : H →ₗᵢ⋆[ℂ] H) {A : H →L[ℂ] H} (hAΩ : A Ω = Ω)
    (M : ℝ) (w : H) : fakeP Ω Θ A M Ω w = A w := by
  have h1 : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  rw [fakeP_apply, perp_self hΩ, map_zero, inner_zero_left, mul_zero, zero_smul, add_zero, h1,
    one_smul, one_mul, hAΩ]
  abel

/-- Filling the second hole with the vacuum: `P(v, Ω) = A v`. -/
theorem fakeP_vac_right {Ω : H} (hΩ : ‖Ω‖ = 1) (Θ : H →ₗᵢ⋆[ℂ] H) {A : H →L[ℂ] H}
    (hAΩ : A Ω = Ω) (M : ℝ) (v : H) : fakeP Ω Θ A M v Ω = A v := by
  have h1 : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  rw [fakeP_apply, perp_self hΩ, inner_zero_right, mul_zero, zero_smul, add_zero, h1,
    one_smul, mul_one, hAΩ]
  abel

/-- "Filling them with vacua leaves a disk, so we normalize `P(|0⟩, |0⟩) = |0⟩`." -/
theorem fakeP_vac_vac {Ω : H} (hΩ : ‖Ω‖ = 1) (Θ : H →ₗᵢ⋆[ℂ] H) {A : H →L[ℂ] H}
    (hAΩ : A Ω = Ω) (M : ℝ) : fakeP Ω Θ A M Ω Ω = Ω := by
  rw [fakeP_vac hΩ Θ hAΩ, hAΩ]

/-- Norm bound for `fakeP` when `A` is a contraction: `‖P(v, w)‖ ≤ (3 + M) ‖v‖ ‖w‖`. -/
theorem norm_fakeP_le {Ω : H} (hΩ : ‖Ω‖ = 1) (Θ : H →ₗᵢ⋆[ℂ] H) {A : H →L[ℂ] H}
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) {M : ℝ} (hM : 0 ≤ M) (v w : H) :
    ‖fakeP Ω Θ A M v w‖ ≤ (3 + M) * ‖v‖ * ‖w‖ := by
  have hv : ‖⟪Ω, v⟫_ℂ‖ ≤ ‖v‖ := by simpa [hΩ] using norm_inner_le_norm (𝕜 := ℂ) Ω v
  have hw : ‖⟪Ω, w⟫_ℂ‖ ≤ ‖w‖ := by simpa [hΩ] using norm_inner_le_norm (𝕜 := ℂ) Ω w
  have t1 : ‖⟪Ω, v⟫_ℂ • A w‖ ≤ ‖v‖ * ‖w‖ := by
    rw [norm_smul]
    exact mul_le_mul hv (hA w) (norm_nonneg _) (norm_nonneg _)
  have t2 : ‖⟪Ω, w⟫_ℂ • A v‖ ≤ ‖v‖ * ‖w‖ := by
    rw [norm_smul, mul_comm]
    exact mul_le_mul (hA v) hw (norm_nonneg _) (norm_nonneg _)
  have t3 : ‖(⟪Ω, v⟫_ℂ * ⟪Ω, w⟫_ℂ) • Ω‖ ≤ ‖v‖ * ‖w‖ := by
    rw [norm_smul, hΩ, mul_one, norm_mul]
    exact mul_le_mul hv hw (norm_nonneg _) (norm_nonneg _)
  have t4 : ‖((M : ℂ) * ⟪Θ (perp Ω v), perp Ω w⟫_ℂ) • Ω‖ ≤ M * (‖v‖ * ‖w‖) := by
    rw [norm_smul, hΩ, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
    refine mul_le_mul_of_nonneg_left ?_ hM
    calc ‖⟪Θ (perp Ω v), perp Ω w⟫_ℂ‖ ≤ ‖Θ (perp Ω v)‖ * ‖perp Ω w‖ := norm_inner_le_norm _ _
      _ = ‖perp Ω v‖ * ‖perp Ω w‖ := by rw [Θ.norm_map]
      _ ≤ ‖v‖ * ‖w‖ :=
        mul_le_mul (norm_perp_le hΩ v) (norm_perp_le hΩ w) (norm_nonneg _) (norm_nonneg _)
  rw [fakeP_apply]
  have s1 := norm_add_le (⟪Ω, v⟫_ℂ • A w + ⟪Ω, w⟫_ℂ • A v - (⟪Ω, v⟫_ℂ * ⟪Ω, w⟫_ℂ) • Ω)
    (((M : ℂ) * ⟪Θ (perp Ω v), perp Ω w⟫_ℂ) • Ω)
  have s2 := norm_sub_le (⟪Ω, v⟫_ℂ • A w + ⟪Ω, w⟫_ℂ • A v) ((⟪Ω, v⟫_ℂ * ⟪Ω, w⟫_ℂ) • Ω)
  have s3 := norm_add_le (⟪Ω, v⟫_ℂ • A w) (⟪Ω, w⟫_ℂ • A v)
  linarith

/-- The trilinear bound for `fakeP` (the model's version of Eq. (14), with
`exp I⁽³⁾(1/2) = 3 + M`): `|⟨φ|P(v, w)⟩| ≤ (3 + M) ‖φ‖ ‖v‖ ‖w‖` when `A` is a contraction. -/
theorem fakeP_bound {Ω : H} (hΩ : ‖Ω‖ = 1) (Θ : H →ₗᵢ⋆[ℂ] H) {A : H →L[ℂ] H}
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) {M : ℝ} (hM : 0 ≤ M) (φ v w : H) :
    ‖⟪φ, fakeP Ω Θ A M v w⟫_ℂ‖ ≤ (3 + M) * ‖φ‖ * ‖v‖ * ‖w‖ := by
  calc ‖⟪φ, fakeP Ω Θ A M v w⟫_ℂ‖ ≤ ‖φ‖ * ‖fakeP Ω Θ A M v w‖ := norm_inner_le_norm _ _
    _ ≤ ‖φ‖ * ((3 + M) * ‖v‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (norm_fakeP_le hΩ Θ hA hM v w) (norm_nonneg _)
    _ = (3 + M) * ‖φ‖ * ‖v‖ * ‖w‖ := by ring

section ReflectionPositivity

variable [CompleteSpace H]

/-- The value of the reflection form of `fakeP` on the diagonal: with `a = ⟨Ω|v⟩`,
`⟨ψ|P(Θv, v)⟩ = |a|² z + 2 Re (conj a ⟨A†ψ|v⊥⟩) + M z ‖v⊥‖²`, a real number. -/
theorem inner_fakeP_reflect {Ω : H} {Θ : H →ₗᵢ⋆[ℂ] H} (hΘΩ : Θ Ω = Ω)
    (hΘΘ : ∀ x, Θ (Θ x) = x) {A : H →L[ℂ] H} (hAΩ : A Ω = Ω) (hAΘ : ∀ x, A (Θ x) = Θ (A x))
    (M : ℝ) {ψ : H} (hψ : Θ ψ = ψ) {z : ℝ} (hψΩ : ⟪ψ, Ω⟫_ℂ = z) (v : H) :
    ⟪ψ, fakeP Ω Θ A M (Θ v) v⟫_ℂ
      = ((‖⟪Ω, v⟫_ℂ‖ ^ 2 * z
          + 2 * (conj ⟪Ω, v⟫_ℂ * ⟪ContinuousLinearMap.adjoint A ψ, perp Ω v⟫_ℂ).re
          + M * z * ‖perp Ω v‖ ^ 2 : ℝ) : ℂ) := by
  set a : ℂ := ⟪Ω, v⟫_ℂ with ha
  set p : H := perp Ω v with hp
  set k : ℂ := ⟪ContinuousLinearMap.adjoint A ψ, p⟫_ℂ with hk
  have h1 : ⟪Ω, Θ v⟫_ℂ = conj a := by
    conv_lhs => rw [← hΘΩ]
    rw [inner_map_map_of_antilinear, inner_conj_symm]
  have h2 : ⟪Θ (perp Ω (Θ v)), p⟫_ℂ = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    rw [perp_antilinear Θ hΘΩ, hΘΘ, ← hp, inner_self_eq_norm_sq_to_K]
    simp
  have hv : v = p + a • Ω := by rw [hp, perp, ← ha]; abel
  have h3 : ⟪ψ, A v⟫_ℂ = k + a * z := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, inner_add_right, inner_smul_right, hAΩ, hψΩ, hk,
      ContinuousLinearMap.adjoint_inner_left]
  have h4 : ⟪ψ, A (Θ v)⟫_ℂ = conj (k + a * z) := by
    rw [hAΘ]
    conv_lhs => rw [← hψ]
    rw [inner_map_map_of_antilinear, ← h3, inner_conj_symm]
  rw [fakeP_apply, h1, ← ha, h2, inner_add_right, inner_sub_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, h3, h4, hψΩ]
  push_cast
  rw [Complex.re_eq_add_conj, ← Complex.conj_mul' a]
  simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- **Reflection positivity of the model amplitude.**  Let `Θ` be an antilinear isometric
involution fixing `Ω`, let `A` fix `Ω` and commute with `Θ`, and let `ψ` be `Θ`-invariant with
vacuum component `⟨ψ|Ω⟩ = z > 0` and `‖A†ψ‖² ≤ M z²`.  Then `⟨ψ|P(Θv, v)⟩` is a nonnegative real
for every `v` (the model's version of "`⟨ψ_u|P(Θv, w)⟩` is a positive semidefinite form").

Indeed the value is `|a|² z + 2 Re (conj a ⟨A†ψ|v⊥⟩) + M z ‖v⊥‖² ≥ (z|a| - ‖A†ψ‖‖v⊥‖)²/z`. -/
theorem fakeP_rp {Ω : H} {Θ : H →ₗᵢ⋆[ℂ] H} (hΘΩ : Θ Ω = Ω)
    (hΘΘ : ∀ x, Θ (Θ x) = x) {A : H →L[ℂ] H} (hAΩ : A Ω = Ω) (hAΘ : ∀ x, A (Θ x) = Θ (A x))
    {M : ℝ} {ψ : H} (hψ : Θ ψ = ψ) {z : ℝ} (hz : 0 < z) (hψΩ : ⟪ψ, Ω⟫_ℂ = z)
    (hM : ‖ContinuousLinearMap.adjoint A ψ‖ ^ 2 ≤ M * z ^ 2) (v : H) :
    0 ≤ (⟪ψ, fakeP Ω Θ A M (Θ v) v⟫_ℂ).re ∧ (⟪ψ, fakeP Ω Θ A M (Θ v) v⟫_ℂ).im = 0 := by
  rw [inner_fakeP_reflect hΘΩ hΘΘ hAΩ hAΘ M hψ hψΩ v, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  set a : ℂ := ⟪Ω, v⟫_ℂ
  set p : H := perp Ω v
  set χ : H := ContinuousLinearMap.adjoint A ψ
  have hk : ‖conj a * ⟪χ, p⟫_ℂ‖ ≤ ‖a‖ * (‖χ‖ * ‖p‖) := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  have hre : -(‖a‖ * (‖χ‖ * ‖p‖)) ≤ (conj a * ⟪χ, p⟫_ℂ).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm (conj a * ⟪χ, p⟫_ℂ))).1
    linarith
  have key : 0 ≤ z * (‖a‖ ^ 2 * z + 2 * (conj a * ⟪χ, p⟫_ℂ).re + M * z * ‖p‖ ^ 2) := by
    have h1 : 0 ≤ (z * ‖a‖ - ‖χ‖ * ‖p‖) ^ 2 := sq_nonneg _
    have h2 : ‖χ‖ ^ 2 * ‖p‖ ^ 2 ≤ M * z ^ 2 * ‖p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hM (sq_nonneg _)
    have h3 : z * (2 * -(‖a‖ * (‖χ‖ * ‖p‖))) ≤ z * (2 * (conj a * ⟪χ, p⟫_ℂ).re) :=
      mul_le_mul_of_nonneg_left (by linarith) hz.le
    nlinarith
  exact le_of_mul_le_mul_left (by simpa using key) hz

end ReflectionPositivity

/-! ### The transfer operator `e^{-sD} U e^{-tD}` -/

variable {ι : Type*}

/-- The operator `e^{-sD} U e^{-tD}`, where `D` is diagonal in the Hilbert basis `b` with
eigenvalues `Δ` and `U` is unitary.  With `s = π/3`, `t = ℓ` this is the shape of the transfer
operator of the vacuum-filled annulus in Sec. S4 of the paper. -/
noncomputable def transferOp (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ) (U : H ≃ₗᵢ[ℂ] H) (s t : ℝ) :
    H →L[ℂ] H :=
  (expNegD b Δ s).comp ((U : H →L[ℂ] H).comp (expNegD b Δ t))

/-- `transferOp b Δ U s t x = e^{-sD} (U (e^{-tD} x))` (this is the right-hand side of the field
`BulkCFT.P_vac`). -/
theorem transferOp_apply (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ) (U : H ≃ₗᵢ[ℂ] H) (s t : ℝ)
    (x : H) : transferOp b Δ U s t x = expNegD b Δ s (U (expNegD b Δ t x)) := rfl

/-- The transfer operator fixes a zero mode of `D` that is fixed by `U` (the vacuum). -/
theorem transferOp_vac (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i)
    {U : H ≃ₗᵢ[ℂ] H} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {i : ι} (hi : Δ i = 0)
    (hU : U (b i) = b i) : transferOp b Δ U s t (b i) = b i := by
  rw [transferOp_apply, expNegD_apply_eigen b hΔ ht hi, hU, expNegD_apply_eigen b hΔ hs hi]

/-- The transfer operator is a contraction. -/
theorem norm_transferOp_apply_le (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i)
    (U : H ≃ₗᵢ[ℂ] H) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) :
    ‖transferOp b Δ U s t x‖ ≤ ‖x‖ := by
  rw [transferOp_apply]
  calc ‖expNegD b Δ s (U (expNegD b Δ t x))‖ ≤ ‖U (expNegD b Δ t x)‖ :=
        norm_expNegD_apply_le b hΔ hs _
    _ = ‖expNegD b Δ t x‖ := U.norm_map _
    _ ≤ ‖x‖ := norm_expNegD_apply_le b hΔ ht _

section Adjoint

variable [CompleteSpace H]

/-- The adjoint of the transfer operator: `(e^{-sD} U e^{-tD})† = e^{-tD} U† e^{-sD}`. -/
theorem adjoint_transferOp_apply (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i)
    (U : H ≃ₗᵢ[ℂ] H) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) :
    ContinuousLinearMap.adjoint (transferOp b Δ U s t) x
      = expNegD b Δ t (U.symm (expNegD b Δ s x)) := by
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, transferOp_apply, inner_expNegD_left b hΔ hs,
    ← inner_expNegD_left b hΔ ht]
  conv_rhs => rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

/-- `‖(e^{-sD} U e^{-tD})† x‖ ≤ ‖e^{-sD} x‖`. -/
theorem norm_adjoint_transferOp_apply_le (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ}
    (hΔ : ∀ i, 0 ≤ Δ i) (U : H ≃ₗᵢ[ℂ] H) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) :
    ‖ContinuousLinearMap.adjoint (transferOp b Δ U s t) x‖ ≤ ‖expNegD b Δ s x‖ := by
  rw [adjoint_transferOp_apply b hΔ U hs ht]
  calc ‖expNegD b Δ t (U.symm (expNegD b Δ s x))‖ ≤ ‖U.symm (expNegD b Δ s x)‖ :=
        norm_expNegD_apply_le b hΔ ht _
    _ = ‖expNegD b Δ s x‖ := U.symm.norm_map _

end Adjoint

end Generic

/-! ## The space `ℓ²(ι, ℂ)`: standard basis and complex conjugation -/

section StdBasis

/-- The standard Hilbert basis of `ℓ²(ι, ℂ) = lp (fun _ : ι => ℂ) 2`. -/
noncomputable def stdBasis (ι : Type*) : HilbertBasis ι ℂ (lp (fun _ : ι => ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

variable {ι : Type*}

/-- The coordinate isometry of the standard basis is the identity. -/
theorem stdBasis_repr (x : lp (fun _ : ι => ℂ) 2) : (stdBasis ι).repr x = x := rfl

/-- The coefficients in the standard basis are the coordinates: `⟨eᵢ|x⟩ = xᵢ`. -/
@[simp]
theorem inner_stdBasis (i : ι) (x : lp (fun _ : ι => ℂ) 2) : ⟪stdBasis ι i, x⟫_ℂ = x i := by
  rw [← (stdBasis ι).repr_apply_apply, stdBasis_repr]

/-- `⟨x|eᵢ⟩ = conj xᵢ`. -/
theorem inner_stdBasis_right (x : lp (fun _ : ι => ℂ) 2) (i : ι) :
    ⟪x, stdBasis ι i⟫_ℂ = conj (x i) := by
  rw [← inner_conj_symm, inner_stdBasis]

/-- The standard basis vectors are unit vectors. -/
@[simp]
theorem norm_stdBasis (i : ι) : ‖stdBasis ι i‖ = 1 := (stdBasis ι).orthonormal.1 i

/-- The `i`-th coordinate of the `i`-th standard basis vector is `1`. -/
@[simp]
theorem stdBasis_apply_self (i : ι) : stdBasis ι i i = 1 := by
  rw [← inner_stdBasis, inner_self_eq_norm_sq_to_K, norm_stdBasis]
  simp

/-- The other coordinates of the `i`-th standard basis vector vanish. -/
theorem stdBasis_apply_ne {i j : ι} (h : j ≠ i) : stdBasis ι i j = 0 := by
  rw [← inner_stdBasis]
  exact (stdBasis ι).orthonormal.2 h

/-- The standard basis vectors are Mathlib's `lp.single 2 i 1`. -/
theorem stdBasis_eq_single [DecidableEq ι] (i : ι) :
    stdBasis ι i = lp.single 2 i (1 : ℂ) := by
  apply lp.ext
  funext j
  by_cases h : j = i
  · subst h
    simp
  · rw [stdBasis_apply_ne h, lp.single_apply_ne _ _ _ h]

/-- Membership in `ℓ²` as square summability. -/
theorem memℓp_two_iff {f : ι → ℂ} : Memℓp f 2 ↔ Summable (fun i => ‖f i‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

/-- Parseval in coordinates: `∑ᵢ |xᵢ|² = ‖x‖²`. -/
theorem hasSum_norm_sq_coord (x : lp (fun _ : ι => ℂ) 2) :
    HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using hasSum_norm_sq_inner (stdBasis ι) x

/-- Coordinates of a diagonal operator in the standard basis. -/
theorem diagOp_stdBasis_apply {f : ι → ℂ} (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C)
    (x : lp (fun _ : ι => ℂ) 2) (i : ι) : diagOp (stdBasis ι) f x i = f i * x i := by
  rw [← inner_stdBasis, inner_basis_diagOp _ hf, inner_stdBasis]

/-- Coordinates of `e^{-sD}` in the standard basis. -/
theorem expNegD_stdBasis_apply {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ} (hs : 0 ≤ s)
    (x : lp (fun _ : ι => ℂ) 2) (i : ι) :
    expNegD (stdBasis ι) Δ s x i = (Real.exp (-(s * Δ i)) : ℂ) * x i :=
  diagOp_stdBasis_apply (exists_bound_exp_neg hΔ hs) x i

/-- Pointwise complex conjugation on `ℓ²(ι, ℂ)`, an antilinear isometry.  In the model it plays
the role of the antilinear reflection `Θ` of the paper. -/
noncomputable def conjOp (ι : Type*) :
    lp (fun _ : ι => ℂ) 2 →ₗᵢ⋆[ℂ] lp (fun _ : ι => ℂ) 2 where
  toFun := star
  map_add' := star_add
  map_smul' c x := star_smul c x
  norm_map' := norm_star

/-- Coordinates of `conjOp x`. -/
@[simp]
theorem conjOp_apply (x : lp (fun _ : ι => ℂ) 2) (i : ι) : conjOp ι x i = conj (x i) := rfl

/-- `conjOp` is an involution. -/
@[simp]
theorem conjOp_conjOp (x : lp (fun _ : ι => ℂ) 2) : conjOp ι (conjOp ι x) = x := by
  apply lp.ext
  funext i
  simp

/-- `conjOp` fixes every vector of the standard basis. -/
@[simp]
theorem conjOp_stdBasis (i : ι) : conjOp ι (stdBasis ι i) = stdBasis ι i := by
  apply lp.ext
  funext j
  rw [conjOp_apply]
  by_cases h : j = i
  · subst h
    simp
  · rw [stdBasis_apply_ne h, map_zero]

/-- A vector with real coordinates is fixed by `conjOp`. -/
theorem conjOp_eq_self_of_real {x : lp (fun _ : ι => ℂ) 2} (hx : ∀ i, conj (x i) = x i) :
    conjOp ι x = x := by
  apply lp.ext
  funext i
  rw [conjOp_apply, hx]

/-- Conjugating a diagonal operator by `conjOp` conjugates its eigenvalues (no boundedness
hypothesis is needed: both sides are the junk value `0` for unbounded eigenvalues). -/
theorem conjOp_diagOp (f : ι → ℂ) (x : lp (fun _ : ι => ℂ) 2) :
    conjOp ι (diagOp (stdBasis ι) f x)
      = diagOp (stdBasis ι) (fun i => conj (f i)) (conjOp ι x) := by
  by_cases hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C
  · have hf' : ∃ C : ℝ, ∀ i, ‖conj (f i)‖ ≤ C := by
      obtain ⟨C, hC⟩ := hf
      exact ⟨C, fun i => by rw [RCLike.norm_conj]; exact hC i⟩
    apply lp.ext
    funext i
    rw [conjOp_apply, diagOp_stdBasis_apply hf, diagOp_stdBasis_apply hf', map_mul, conjOp_apply]
  · have hf' : ¬ ∃ C : ℝ, ∀ i, ‖conj (f i)‖ ≤ C := by
      rintro ⟨C, hC⟩
      exact hf ⟨C, fun i => by simpa [RCLike.norm_conj] using hC i⟩
    rw [diagOp_of_not_bounded _ hf, diagOp_of_not_bounded _ hf']
    simp

/-- `e^{-sD}` (diagonal in the standard basis, real eigenvalues) commutes with `conjOp`. -/
theorem conjOp_expNegD (Δ : ι → ℝ) (s : ℝ) (x : lp (fun _ : ι => ℂ) 2) :
    conjOp ι (expNegD (stdBasis ι) Δ s x) = expNegD (stdBasis ι) Δ s (conjOp ι x) := by
  rw [expNegD, conjOp_diagOp]
  simp only [Complex.conj_ofReal]

/-- The transfer operator `e^{-sD} U e^{-tD}` commutes with `conjOp` if `U` does. -/
theorem transferOp_conjOp (Δ : ι → ℝ)
    {U : lp (fun _ : ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => ℂ) 2}
    (hU : ∀ x, conjOp ι (U x) = U (conjOp ι x)) (s t : ℝ) (x : lp (fun _ : ι => ℂ) 2) :
    transferOp (stdBasis ι) Δ U s t (conjOp ι x)
      = conjOp ι (transferOp (stdBasis ι) Δ U s t x) := by
  rw [transferOp_apply, transferOp_apply, conjOp_expNegD, hU, conjOp_expNegD]

end StdBasis

/-! ## Sums over `S × Bool` -/

section PairSums

variable {S : Type*}

/-- A sum over `S × Bool` from the sums over the two sheets. -/
theorem hasSum_prod_bool {f : S × Bool → ℝ} {a b : ℝ} (h0 : HasSum (fun s => f (s, false)) a)
    (h1 : HasSum (fun s => f (s, true)) b) : HasSum f (a + b) := by
  let e : S ⊕ S ≃ S × Bool := ((Equiv.boolProdEquivSum S).symm).trans (Equiv.prodComm Bool S)
  have h : HasSum (f ∘ e) (a + b) := HasSum.sum h0 h1
  exact (Equiv.hasSum_iff e).mp h

/-- Restriction of a summable family on `S × Bool` to the sheet `false`. -/
theorem summable_prod_bool_false {f : S × Bool → ℝ} (hf : Summable f) :
    Summable (fun s => f (s, false)) :=
  hf.comp_injective (fun _ _ h => (Prod.mk.inj h).1)

/-- Restriction of a summable family on `S × Bool` to the sheet `true`. -/
theorem summable_prod_bool_true {f : S × Bool → ℝ} (hf : Summable f) :
    Summable (fun s => f (s, true)) :=
  hf.comp_injective (fun _ _ h => (Prod.mk.inj h).1)

/-- A sum over `S × Bool` as a sum over `S` of the two sheets. -/
theorem tsum_prod_bool {f : S × Bool → ℝ} (hf : Summable f) :
    ∑' i, f i = ∑' s, (f (s, false) + f (s, true)) := by
  have h0 := summable_prod_bool_false hf
  have h1 := summable_prod_bool_true hf
  rw [(hasSum_prod_bool h0.hasSum h1.hasSum).tsum_eq, h0.tsum_add h1]

end PairSums

/-! ## The doubled space `ℓ²(S × Bool, ℂ)` -/

section Pair

variable {S : Type*}

/-- The doubled state space `ℓ²(S × Bool, ℂ)`: each label `s : S` has a partner `(s, true)`.
Its standard Hilbert basis is `stdBasis (S × Bool)`. -/
abbrev PairSpace (S : Type*) : Type _ := lp (fun _ : S × Bool => ℂ) 2

/-! ### The dimensions `dimPair` -/

open Classical in
/-- Scaling dimensions on the doubled index set `S × Bool`: `dimPair (s, false) = d s`, and the
partner state `(s, true)` has dimension `(2λ - 1) d s` for `s ≠ s₀` and `1` for `s = s₀`. -/
noncomputable def dimPair (s₀ : S) (d : S → ℝ) (lam : ℝ) (i : S × Bool) : ℝ :=
  if i.2 = true then (if i.1 = s₀ then 1 else (2 * lam - 1) * d i.1) else d i.1

/-- On the sheet `false` the dimensions are the given ones: `dimPair (s, false) = d s`. -/
@[simp]
theorem dimPair_false (s₀ : S) (d : S → ℝ) (lam : ℝ) (s : S) :
    dimPair s₀ d lam (s, false) = d s := by
  simp [dimPair]

/-- The partner `(s₀, true)` of the vacuum has dimension `1`. -/
@[simp]
theorem dimPair_true_vac (s₀ : S) (d : S → ℝ) (lam : ℝ) :
    dimPair s₀ d lam (s₀, true) = 1 := by
  simp [dimPair]

/-- The partner `(s, true)` of `s ≠ s₀` has dimension `(2λ - 1) d s`. -/
theorem dimPair_true_of_ne (d : S → ℝ) (lam : ℝ) {s₀ s : S} (h : s ≠ s₀) :
    dimPair s₀ d lam (s, true) = (2 * lam - 1) * d s := by
  simp [dimPair, h]

/-- The vacuum `(s₀, false)` has dimension zero. -/
theorem dimPair_vac {s₀ : S} {d : S → ℝ} (hd : d s₀ = 0) (lam : ℝ) :
    dimPair s₀ d lam (s₀, false) = 0 := by
  rw [dimPair_false, hd]

/-- The dimensions are nonnegative for `d ≥ 0` and `λ ≥ 1`. -/
theorem dimPair_nonneg (s₀ : S) {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) {lam : ℝ} (hlam : 1 ≤ lam)
    (i : S × Bool) : 0 ≤ dimPair s₀ d lam i := by
  obtain ⟨s, b⟩ := i
  cases b
  · rw [dimPair_false]
    exact hd s
  · by_cases h : s = s₀
    · subst h
      rw [dimPair_true_vac]
      exact zero_le_one
    · rw [dimPair_true_of_ne d lam h]
      exact mul_nonneg (by linarith) (hd s)

/-- The gap of the doubled spectrum: if `g ≤ d s` for `s ≠ s₀`, `0 ≤ g ≤ 1` and `λ ≥ 1`, then
every state other than the vacuum `(s₀, false)` has dimension at least `g`. -/
theorem le_dimPair {s₀ : S} {d : S → ℝ} {lam g : ℝ} (hlam : 1 ≤ lam) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hgap : ∀ s, s ≠ s₀ → g ≤ d s) (i : S × Bool) (hi : i ≠ (s₀, false)) :
    g ≤ dimPair s₀ d lam i := by
  obtain ⟨s, b⟩ := i
  cases b
  · have hs : s ≠ s₀ := fun h => hi (by rw [h])
    rw [dimPair_false]
    exact hgap s hs
  · by_cases h : s = s₀
    · subst h
      rw [dimPair_true_vac]
      exact hg1
    · rw [dimPair_true_of_ne d lam h]
      have h1 := hgap s h
      nlinarith

/-! ### Rotations in the planes `(s, false), (s, true)` -/

/-- Coordinates of the rotation by the angle `θ s` in the plane `(s, false), (s, true)`. -/
noncomputable def rotCoord (θ : S → ℝ) (x : S × Bool → ℂ) : S × Bool → ℂ
  | (s, false) => (Real.cos (θ s) : ℂ) * x (s, false) - (Real.sin (θ s) : ℂ) * x (s, true)
  | (s, true) => (Real.sin (θ s) : ℂ) * x (s, false) + (Real.cos (θ s) : ℂ) * x (s, true)

/-- A plane rotation preserves the squared norm in each plane. -/
theorem norm_sq_rotCoord (θ : S → ℝ) (x : S × Bool → ℂ) (s : S) :
    ‖rotCoord θ x (s, false)‖ ^ 2 + ‖rotCoord θ x (s, true)‖ ^ 2
      = ‖x (s, false)‖ ^ 2 + ‖x (s, true)‖ ^ 2 := by
  simp only [rotCoord, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination ((x (s, false)).re ^ 2 + (x (s, false)).im ^ 2 + (x (s, true)).re ^ 2
    + (x (s, true)).im ^ 2) * Real.sin_sq_add_cos_sq (θ s)

/-- Rotating by `θ` and then by `-θ` is the identity. -/
theorem rotCoord_rotCoord_neg (θ : S → ℝ) (x : S × Bool → ℂ) :
    rotCoord (-θ) (rotCoord θ x) = x := by
  funext ⟨s, b⟩
  have h : (Real.sin (θ s) : ℂ) ^ 2 + (Real.cos (θ s) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (θ s)
  cases b
  · simp only [rotCoord, Pi.neg_apply, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    linear_combination x (s, false) * h
  · simp only [rotCoord, Pi.neg_apply, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    linear_combination x (s, true) * h

/-- The rotated coordinates of an `ℓ²` vector are in `ℓ²`. -/
theorem memℓp_rotCoord (θ : S → ℝ) (x : PairSpace S) : Memℓp (rotCoord θ x) 2 := by
  rw [memℓp_two_iff]
  have hx : Summable (fun i : S × Bool => ‖x i‖ ^ 2) := (hasSum_norm_sq_coord x).summable
  have h0 := summable_prod_bool_false hx
  have h1 := summable_prod_bool_true hx
  have h01 := h0.add h1
  have hs : HasSum (fun i : S × Bool => ‖x (i.1, false)‖ ^ 2 + ‖x (i.1, true)‖ ^ 2)
      (∑' s, (‖x (s, false)‖ ^ 2 + ‖x (s, true)‖ ^ 2)
        + ∑' s, (‖x (s, false)‖ ^ 2 + ‖x (s, true)‖ ^ 2)) :=
    hasSum_prod_bool h01.hasSum h01.hasSum
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) hs.summable
  obtain ⟨s, b⟩ := i
  have h := norm_sq_rotCoord θ x s
  cases b
  · nlinarith [sq_nonneg ‖rotCoord θ (⇑x) (s, true)‖]
  · nlinarith [sq_nonneg ‖rotCoord θ (⇑x) (s, false)‖]

/-- The linear map underlying `rotAngle`.  (Auxiliary; use `rotAngle`.) -/
noncomputable def rotLin (θ : S → ℝ) : PairSpace S →ₗ[ℂ] PairSpace S where
  toFun x := ⟨rotCoord θ x, memℓp_rotCoord θ x⟩
  map_add' x y := by
    apply lp.ext
    funext ⟨s, b⟩
    cases b <;> simp only [rotCoord, lp.coeFn_add, Pi.add_apply] <;> ring
  map_smul' c x := by
    apply lp.ext
    funext ⟨s, b⟩
    cases b <;> simp only [rotCoord, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> ring

/-- Coordinates of `rotLin θ x`. -/
theorem rotLin_apply (θ : S → ℝ) (x : PairSpace S) : ⇑(rotLin θ x) = rotCoord θ x := rfl

/-- `rotLin (-θ)` is a left inverse of `rotLin θ`. -/
theorem rotLin_rotLin_neg (θ : S → ℝ) (x : PairSpace S) : rotLin (-θ) (rotLin θ x) = x := by
  apply lp.ext
  rw [rotLin_apply, rotLin_apply, rotCoord_rotCoord_neg]

/-- `rotLin θ` is an isometry. -/
theorem norm_rotLin (θ : S → ℝ) (x : PairSpace S) : ‖rotLin θ x‖ = ‖x‖ := by
  have h1 := hasSum_norm_sq_coord (rotLin θ x)
  have h2 := hasSum_norm_sq_coord x
  have h3 : ‖rotLin θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← h1.tsum_eq, ← h2.tsum_eq, tsum_prod_bool h1.summable, tsum_prod_bool h2.summable]
    refine tsum_congr fun s => ?_
    rw [rotLin_apply]
    exact norm_sq_rotCoord θ x s
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3

/-- The unitary that rotates by the angle `θ s` in each plane spanned by the basis vectors
`(s, false)` and `(s, true)`:
`(x_f, x_t) ↦ (cos θ · x_f - sin θ · x_t, sin θ · x_f + cos θ · x_t)`. -/
noncomputable def rotAngle (θ : S → ℝ) : PairSpace S ≃ₗᵢ[ℂ] PairSpace S where
  toLinearEquiv :=
    { rotLin θ with
      invFun := rotLin (-θ)
      left_inv := rotLin_rotLin_neg θ
      right_inv := fun x => by
        have h := rotLin_rotLin_neg (-θ) x
        rwa [neg_neg] at h }
  norm_map' := norm_rotLin θ

/-- The `(s, false)` coordinate of `rotAngle θ x`. -/
theorem rotAngle_apply_false (θ : S → ℝ) (x : PairSpace S) (s : S) :
    rotAngle θ x (s, false)
      = (Real.cos (θ s) : ℂ) * x (s, false) - (Real.sin (θ s) : ℂ) * x (s, true) := rfl

/-- The `(s, true)` coordinate of `rotAngle θ x`. -/
theorem rotAngle_apply_true (θ : S → ℝ) (x : PairSpace S) (s : S) :
    rotAngle θ x (s, true)
      = (Real.sin (θ s) : ℂ) * x (s, false) + (Real.cos (θ s) : ℂ) * x (s, true) := rfl

/-- The inverse of the rotation by `θ` is the rotation by `-θ`. -/
theorem rotAngle_symm (θ : S → ℝ) : (rotAngle θ).symm = rotAngle (-θ) := by
  ext x
  rfl

/-- Rotations (real matrix entries) commute with complex conjugation. -/
theorem conjOp_rotAngle (θ : S → ℝ) (x : PairSpace S) :
    conjOp (S × Bool) (rotAngle θ x) = rotAngle θ (conjOp (S × Bool) x) := by
  apply lp.ext
  funext ⟨s, b⟩
  cases b
  · simp only [conjOp_apply, rotAngle_apply_false, map_sub, map_mul, Complex.conj_ofReal]
  · simp only [conjOp_apply, rotAngle_apply_true, map_add, map_mul, Complex.conj_ofReal]

/-! ### The rotation `rot` -/

open Classical in
/-- The angle of `rot`: `0` in the vacuum plane `s = s₀` and `π/4` in all others. -/
noncomputable def rotAngleFun (s₀ : S) (s : S) : ℝ := if s = s₀ then 0 else Real.pi / 4

/-- The angle of `rot` in the vacuum plane is `0`. -/
theorem rotAngleFun_vac (s₀ : S) : rotAngleFun s₀ s₀ = 0 := by simp [rotAngleFun]

/-- The angle of `rot` in the planes `s ≠ s₀` is `π/4`. -/
theorem rotAngleFun_of_ne {s₀ s : S} (h : s ≠ s₀) : rotAngleFun s₀ s = Real.pi / 4 := by
  simp [rotAngleFun, h]

/-- The rotation by 45° in each plane spanned by `(s, false), (s, true)`, `s ≠ s₀`, and the
identity on the `s₀` plane.  In the model it plays the role of the unitary `U` implementing the
disk automorphism. -/
noncomputable def rot (s₀ : S) : PairSpace S ≃ₗᵢ[ℂ] PairSpace S := rotAngle (rotAngleFun s₀)

/-- The inverse of `rot` is the rotation by the opposite angles. -/
theorem rot_symm (s₀ : S) : (rot s₀).symm = rotAngle (-rotAngleFun s₀) := rotAngle_symm _

/-- `rot` is the identity on the `s₀` plane. -/
theorem rot_apply_vac (s₀ : S) (x : PairSpace S) (b : Bool) : rot s₀ x (s₀, b) = x (s₀, b) := by
  cases b
  · rw [rot, rotAngle_apply_false, rotAngleFun_vac]
    simp
  · rw [rot, rotAngle_apply_true, rotAngleFun_vac]
    simp

/-- `rot.symm` is the identity on the `s₀` plane. -/
theorem rot_symm_apply_vac (s₀ : S) (x : PairSpace S) (b : Bool) :
    (rot s₀).symm x (s₀, b) = x (s₀, b) := by
  cases b
  · rw [rot_symm, rotAngle_apply_false, Pi.neg_apply, rotAngleFun_vac]
    simp
  · rw [rot_symm, rotAngle_apply_true, Pi.neg_apply, rotAngleFun_vac]
    simp

/-- The `(s, false)` coordinate of `rot x` for `s ≠ s₀`: `(x_f - x_t)/√2`. -/
theorem rot_apply_false {s₀ s : S} (h : s ≠ s₀) (x : PairSpace S) :
    rot s₀ x (s, false) = ((√2 / 2 : ℝ) : ℂ) * (x (s, false) - x (s, true)) := by
  rw [rot, rotAngle_apply_false, rotAngleFun_of_ne h, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  ring

/-- The `(s, true)` coordinate of `rot x` for `s ≠ s₀`: `(x_f + x_t)/√2`. -/
theorem rot_apply_true {s₀ s : S} (h : s ≠ s₀) (x : PairSpace S) :
    rot s₀ x (s, true) = ((√2 / 2 : ℝ) : ℂ) * (x (s, false) + x (s, true)) := by
  rw [rot, rotAngle_apply_true, rotAngleFun_of_ne h, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  ring

/-- The `(s, false)` coordinate of `rot.symm x` for `s ≠ s₀`: `(x_f + x_t)/√2`. -/
theorem rot_symm_apply_false {s₀ s : S} (h : s ≠ s₀) (x : PairSpace S) :
    (rot s₀).symm x (s, false) = ((√2 / 2 : ℝ) : ℂ) * (x (s, false) + x (s, true)) := by
  rw [rot_symm, rotAngle_apply_false, Pi.neg_apply, rotAngleFun_of_ne h, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

/-- The `(s, true)` coordinate of `rot.symm x` for `s ≠ s₀`: `(x_t - x_f)/√2`. -/
theorem rot_symm_apply_true {s₀ s : S} (h : s ≠ s₀) (x : PairSpace S) :
    (rot s₀).symm x (s, true) = ((√2 / 2 : ℝ) : ℂ) * (x (s, true) - x (s, false)) := by
  rw [rot_symm, rotAngle_apply_true, Pi.neg_apply, rotAngleFun_of_ne h, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

/-- `rot` fixes every vector supported in the vacuum plane. -/
theorem rot_eq_self {s₀ : S} {x : PairSpace S} (hx : ∀ s, s ≠ s₀ → ∀ b, x (s, b) = 0) :
    rot s₀ x = x := by
  apply lp.ext
  funext ⟨s, b⟩
  by_cases h : s = s₀
  · subst h
    exact rot_apply_vac s x b
  · cases b
    · rw [rot_apply_false h, hx s h false, hx s h true]
      simp
    · rw [rot_apply_true h, hx s h false, hx s h true]
      simp

/-- `rot` fixes the vacuum `stdBasis (s₀, false)` ("disk automorphisms preserve the vacuum"). -/
theorem rot_vac (s₀ : S) :
    rot s₀ (stdBasis (S × Bool) (s₀, false)) = stdBasis (S × Bool) (s₀, false) := by
  refine rot_eq_self fun s h b => stdBasis_apply_ne ?_
  exact fun h' => h (Prod.mk.inj h').1

/-- `rot.symm` fixes the vacuum. -/
theorem rot_symm_vac (s₀ : S) :
    (rot s₀).symm (stdBasis (S × Bool) (s₀, false)) = stdBasis (S × Bool) (s₀, false) := by
  rw [LinearIsometryEquiv.symm_apply_eq, rot_vac]

/-- `rot` commutes with complex conjugation. -/
theorem conjOp_rot (s₀ : S) (x : PairSpace S) :
    conjOp (S × Bool) (rot s₀ x) = rot s₀ (conjOp (S × Bool) x) :=
  conjOp_rotAngle _ x

/-- `rot.symm` commutes with complex conjugation. -/
theorem conjOp_rot_symm (s₀ : S) (x : PairSpace S) :
    conjOp (S × Bool) ((rot s₀).symm x) = (rot s₀).symm (conjOp (S × Bool) x) := by
  rw [rot_symm]
  exact conjOp_rotAngle _ x

/-- `|√2/2|² = 1/2`. -/
theorem norm_sq_sqrt_two_div_two : ‖((√2 / 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Energies and the energy law of `rot` -/

/-- The energy `∑ᵢ dimPair i |⟨eᵢ|x⟩|²` of a vector supported on the sheet `false` is
`∑ₛ d(s) |x(s, false)|²`. -/
theorem hasSum_energy_of_sheet (s₀ : S) (d : S → ℝ) (lam : ℝ) {x : PairSpace S}
    (hx : ∀ s, x (s, true) = 0) {E : ℝ} (h : HasSum (fun s => d s * ‖x (s, false)‖ ^ 2) E) :
    HasSum (fun i => dimPair s₀ d lam i * ‖⟪stdBasis (S × Bool) i, x⟫_ℂ‖ ^ 2) E := by
  simp only [inner_stdBasis]
  have h' : HasSum (fun i => dimPair s₀ d lam i * ‖x i‖ ^ 2) (E + 0) := by
    refine hasSum_prod_bool ?_ ?_
    · simpa using h
    · simp [hx]
  simpa using h'

/-- Summability of the energy implies summability of its restriction to the sheet `false`. -/
theorem summable_sheet_of_summable_energy (s₀ : S) (d : S → ℝ) (lam : ℝ) {x : PairSpace S}
    (hE : Summable (fun i => dimPair s₀ d lam i * ‖⟪stdBasis (S × Bool) i, x⟫_ℂ‖ ^ 2)) :
    Summable (fun s => d s * ‖x (s, false)‖ ^ 2) := by
  simpa using summable_prod_bool_false hE

/-- `tsum` form of `hasSum_energy_of_sheet` (no summability hypothesis is needed). -/
theorem tsum_energy_of_sheet (s₀ : S) (d : S → ℝ) (lam : ℝ) {x : PairSpace S}
    (hx : ∀ s, x (s, true) = 0) :
    ∑' i, dimPair s₀ d lam i * ‖⟪stdBasis (S × Bool) i, x⟫_ℂ‖ ^ 2
      = ∑' s, d s * ‖x (s, false)‖ ^ 2 := by
  by_cases hs : Summable (fun s => d s * ‖x (s, false)‖ ^ 2)
  · exact (hasSum_energy_of_sheet s₀ d lam hx hs.hasSum).tsum_eq
  · rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable]
    exact fun hE => hs (summable_sheet_of_summable_energy s₀ d lam hE)

/-- The energy of `rot.symm x` carried by `(s, false)`, for `x` supported on the sheet `false`:
half of the energy of `x` at `(s, false)`. -/
theorem energy_rot_symm_false {s₀ : S} {d : S → ℝ} (hd0 : d s₀ = 0) (lam : ℝ) {x : PairSpace S}
    (hx : ∀ s, x (s, true) = 0) (s : S) :
    dimPair s₀ d lam (s, false) * ‖(rot s₀).symm x (s, false)‖ ^ 2
      = 1 / 2 * (d s * ‖x (s, false)‖ ^ 2) := by
  rw [dimPair_false]
  by_cases h : s = s₀
  · subst h
    rw [hd0]
    simp
  · rw [rot_symm_apply_false h, hx s, add_zero, norm_mul, mul_pow, norm_sq_sqrt_two_div_two]
    ring

/-- The energy of `rot.symm x` carried by the partner `(s, true)`, for `x` supported on the sheet
`false`: `(2λ - 1)/2` times the energy of `x` at `(s, false)`. -/
theorem energy_rot_symm_true {s₀ : S} {d : S → ℝ} (hd0 : d s₀ = 0) (lam : ℝ) {x : PairSpace S}
    (hx : ∀ s, x (s, true) = 0) (s : S) :
    dimPair s₀ d lam (s, true) * ‖(rot s₀).symm x (s, true)‖ ^ 2
      = (2 * lam - 1) / 2 * (d s * ‖x (s, false)‖ ^ 2) := by
  by_cases h : s = s₀
  · subst h
    rw [rot_symm_apply_vac, hx s, hd0]
    simp
  · rw [dimPair_true_of_ne d lam h, rot_symm_apply_true h, hx s, zero_sub, norm_mul,
      norm_neg, mul_pow, norm_sq_sqrt_two_div_two]
    ring

/-- The energy law of `rot` in terms of the first sheet: for `x` supported on the sheet `false`,
the energy of `rot.symm x` is `λ ∑ₛ d(s) |x(s, false)|²`. -/
theorem hasSum_energy_rot_symm {s₀ : S} {d : S → ℝ} (hd0 : d s₀ = 0) (lam : ℝ) {x : PairSpace S}
    (hx : ∀ s, x (s, true) = 0) (hs : Summable (fun s => d s * ‖x (s, false)‖ ^ 2)) :
    HasSum (fun i => dimPair s₀ d lam i * ‖⟪stdBasis (S × Bool) i, (rot s₀).symm x⟫_ℂ‖ ^ 2)
      (lam * ∑' s, d s * ‖x (s, false)‖ ^ 2) := by
  have h0 : HasSum (fun s => dimPair s₀ d lam (s, false) * ‖(rot s₀).symm x (s, false)‖ ^ 2)
      (1 / 2 * ∑' s, d s * ‖x (s, false)‖ ^ 2) := by
    simp only [energy_rot_symm_false hd0 lam hx]
    exact hs.hasSum.mul_left _
  have h1 : HasSum (fun s => dimPair s₀ d lam (s, true) * ‖(rot s₀).symm x (s, true)‖ ^ 2)
      ((2 * lam - 1) / 2 * ∑' s, d s * ‖x (s, false)‖ ^ 2) := by
    simp only [energy_rot_symm_true hd0 lam hx]
    exact hs.hasSum.mul_left _
  have h := hasSum_prod_bool (f := fun i => dimPair s₀ d lam i * ‖(rot s₀).symm x i‖ ^ 2) h0 h1
  have e : 1 / 2 * ∑' s, d s * ‖x (s, false)‖ ^ 2
      + (2 * lam - 1) / 2 * ∑' s, d s * ‖x (s, false)‖ ^ 2
      = lam * ∑' s, d s * ‖x (s, false)‖ ^ 2 := by ring
  rw [e] at h
  simpa only [inner_stdBasis] using h

/-- **The energy law of `rot`** (the model's version of Eq. (S2),
`⟨D⟩_{U†ψ} = λ ⟨D⟩_ψ`): for `x` with `x (s, true) = 0` for all `s` and finite energy,
`∑ᵢ dimPair i |⟨eᵢ|U†x⟩|² = λ ∑ᵢ dimPair i |⟨eᵢ|x⟩|²`, where `U = rot s₀`.

(In each plane `s ≠ s₀`, `U†` distributes the weight `|x(s, false)|²` equally over the two
states of dimensions `d s` and `(2λ - 1) d s`; the plane `s₀` contributes `0` to both sides
because `d s₀ = 0`.  No assumption on `λ` or on the sign of `d` is needed.) -/
theorem rot_symm_energy {s₀ : S} {d : S → ℝ} (hd0 : d s₀ = 0) (lam : ℝ) {x : PairSpace S}
    (hx : ∀ s, x (s, true) = 0)
    (hE : Summable (fun i => dimPair s₀ d lam i * ‖⟪stdBasis (S × Bool) i, x⟫_ℂ‖ ^ 2)) :
    HasSum (fun i => dimPair s₀ d lam i * ‖⟪stdBasis (S × Bool) i, (rot s₀).symm x⟫_ℂ‖ ^ 2)
      (lam * ∑' i, dimPair s₀ d lam i * ‖⟪stdBasis (S × Bool) i, x⟫_ℂ‖ ^ 2) := by
  rw [tsum_energy_of_sheet s₀ d lam hx]
  exact hasSum_energy_rot_symm hd0 lam hx (summable_sheet_of_summable_energy s₀ d lam hE)

/-! ### Real vectors on the first sheet -/

/-- Coordinates of `realVec`. -/
def realCoord (c : S → ℝ) : S × Bool → ℂ
  | (s, false) => (c s : ℂ)
  | (_, true) => 0

/-- `realCoord c` is in `ℓ²` when `c` is square summable. -/
theorem memℓp_realCoord {c : S → ℝ} (hc : Summable (fun s => c s ^ 2)) :
    Memℓp (realCoord c) 2 := by
  rw [memℓp_two_iff]
  have h : HasSum (fun i => ‖realCoord c i‖ ^ 2) ((∑' s, c s ^ 2) + 0) := by
    refine hasSum_prod_bool ?_ ?_
    · simpa [realCoord] using hc.hasSum
    · simp [realCoord]
  exact h.summable

open Classical in
/-- The vector with real coordinates `c s` at `(s, false)` and `0` at `(s, true)`
(junk value `0` if `c` is not square summable).  In the model, the closed-channel states
`e^{-πuD}|B⟩` are of this form with `c s = e^{-πu d(s)}`. -/
noncomputable def realVec (c : S → ℝ) : PairSpace S :=
  if hc : Summable (fun s => c s ^ 2) then ⟨realCoord c, memℓp_realCoord hc⟩ else 0

/-- The junk value: `realVec c = 0` when `c` is not square summable. -/
theorem realVec_of_not_summable {c : S → ℝ} (hc : ¬ Summable (fun s => c s ^ 2)) :
    realVec c = 0 := by
  rw [realVec, dite_eq_right hc]

/-- The `(s, false)` coordinate of `realVec c` is `c s`. -/
theorem realVec_apply_false {c : S → ℝ} (hc : Summable (fun s => c s ^ 2)) (s : S) :
    realVec c (s, false) = (c s : ℂ) := by
  rw [realVec, dite_eq_left hc]
  rfl

/-- The `(s, true)` coordinates of `realVec c` vanish. -/
@[simp]
theorem realVec_apply_true (c : S → ℝ) (s : S) : realVec c (s, true) = 0 := by
  by_cases hc : Summable (fun s => c s ^ 2)
  · rw [realVec, dite_eq_left hc]
    rfl
  · rw [realVec_of_not_summable hc]
    rfl

/-- `realVec c` is fixed by complex conjugation. -/
@[simp]
theorem conjOp_realVec (c : S → ℝ) : conjOp (S × Bool) (realVec c) = realVec c := by
  by_cases hc : Summable (fun s => c s ^ 2)
  · refine conjOp_eq_self_of_real fun i => ?_
    obtain ⟨s, b⟩ := i
    cases b
    · rw [realVec_apply_false hc, Complex.conj_ofReal]
    · rw [realVec_apply_true, map_zero]
  · rw [realVec_of_not_summable hc, map_zero]

/-- `⟨e_(s,false)|realVec c⟩ = c s`. -/
theorem inner_stdBasis_realVec_false {c : S → ℝ} (hc : Summable (fun s => c s ^ 2)) (s : S) :
    ⟪stdBasis (S × Bool) (s, false), realVec c⟫_ℂ = (c s : ℂ) := by
  rw [inner_stdBasis, realVec_apply_false hc]

/-- `⟨e_(s,true)|realVec c⟩ = 0`. -/
theorem inner_stdBasis_realVec_true (c : S → ℝ) (s : S) :
    ⟪stdBasis (S × Bool) (s, true), realVec c⟫_ℂ = 0 := by
  rw [inner_stdBasis, realVec_apply_true]

/-- `⟨realVec c|e_(s,false)⟩ = c s` (the vacuum component for `s = s₀`). -/
theorem inner_realVec_stdBasis_false {c : S → ℝ} (hc : Summable (fun s => c s ^ 2)) (s : S) :
    ⟪realVec c, stdBasis (S × Bool) (s, false)⟫_ℂ = (c s : ℂ) := by
  rw [inner_stdBasis_right, realVec_apply_false hc, Complex.conj_ofReal]

/-- `‖realVec c‖² = ∑ₛ c(s)²`. -/
theorem hasSum_norm_sq_realVec {c : S → ℝ} (hc : Summable (fun s => c s ^ 2)) :
    HasSum (fun s => c s ^ 2) (‖realVec c‖ ^ 2) := by
  have h2 := (hasSum_norm_sq_coord (realVec c)).tsum_eq
  rw [tsum_prod_bool (hasSum_norm_sq_coord (realVec c)).summable] at h2
  simp only [realVec_apply_true, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, realVec_apply_false hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    at h2
  rw [← h2]
  exact hc.hasSum

/-- `‖realVec c‖² = ∑ₛ c(s)²`. -/
theorem norm_sq_realVec {c : S → ℝ} (hc : Summable (fun s => c s ^ 2)) :
    ‖realVec c‖ ^ 2 = ∑' s, c s ^ 2 :=
  (hasSum_norm_sq_realVec hc).tsum_eq.symm

/-- Monotonicity of `‖realVec c‖` in `|c|`. -/
theorem norm_realVec_le {c c' : S → ℝ} (hc' : Summable (fun s => c' s ^ 2))
    (h : ∀ s, |c s| ≤ |c' s|) : ‖realVec c‖ ≤ ‖realVec c'‖ := by
  have hle : ∀ s, c s ^ 2 ≤ c' s ^ 2 := fun s => sq_le_sq.mpr (h s)
  have hc : Summable (fun s => c s ^ 2) :=
    Summable.of_nonneg_of_le (fun s => sq_nonneg _) hle hc'
  have h2 : ‖realVec c‖ ^ 2 ≤ ‖realVec c'‖ ^ 2 :=
    hasSum_le hle (hasSum_norm_sq_realVec hc) (hasSum_norm_sq_realVec hc')
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- Square summability of the coefficients `e^{-a d(s)}` from summability of `e^{-2a d(s)}`. -/
theorem summable_exp_sq {d : S → ℝ} {a : ℝ}
    (h : Summable (fun s => Real.exp (-(2 * a * d s)))) :
    Summable (fun s => Real.exp (-(a * d s)) ^ 2) := by
  convert h using 2 with s
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- Finite energy of the coefficients `e^{-a d(s)}`, `a > 0`, `d ≥ 0`, from summability of
`e^{-a d(s)}`: `d e^{-2ad} ≤ a⁻¹ e^{-ad}`. -/
theorem summable_mul_exp_sq {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) {a : ℝ} (ha : 0 < a)
    (h : Summable (fun s => Real.exp (-(a * d s)))) :
    Summable (fun s => d s * Real.exp (-(a * d s)) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun s => mul_nonneg (hd s) (sq_nonneg _)) (fun s => ?_)
    (h.mul_left a⁻¹)
  have h1 : a * d s * Real.exp (-(a * d s)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (a * d s)]
  have hE : 0 < Real.exp (-(a * d s)) := Real.exp_pos _
  calc d s * Real.exp (-(a * d s)) ^ 2
      = a⁻¹ * (a * d s * Real.exp (-(a * d s))) * Real.exp (-(a * d s)) := by
        field_simp
    _ ≤ a⁻¹ * 1 * Real.exp (-(a * d s)) := by gcongr
    _ = a⁻¹ * Real.exp (-(a * d s)) := by ring

/-- Square summability is preserved by the damping factors `e^{-t d(s)}`, `t, d ≥ 0`. -/
theorem summable_sq_exp_mul {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) {t : ℝ} (ht : 0 ≤ t) {c : S → ℝ}
    (hc : Summable (fun s => c s ^ 2)) :
    Summable (fun s => (Real.exp (-(t * d s)) * c s) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun s => sq_nonneg _) (fun s => ?_) hc
  have h1 : Real.exp (-(t * d s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (hd s)))
  have h0 : 0 ≤ Real.exp (-(t * d s)) := (Real.exp_pos _).le
  rw [mul_pow]
  have : Real.exp (-(t * d s)) ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  nlinarith [sq_nonneg (c s)]

/-- `e^{-tD}` acts on `realVec c` by multiplying `c s` with `e^{-t d(s)}` (the closed-channel
evolution `e^{-π(u+s)D}|B⟩ = e^{-πsD} e^{-πuD}|B⟩` in the model). -/
theorem expNegD_realVec (s₀ : S) {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) {lam : ℝ} (hlam : 1 ≤ lam)
    {t : ℝ} (ht : 0 ≤ t) {c : S → ℝ} (hc : Summable (fun s => c s ^ 2)) :
    expNegD (stdBasis (S × Bool)) (dimPair s₀ d lam) t (realVec c)
      = realVec (fun s => Real.exp (-(t * d s)) * c s) := by
  have hc' := summable_sq_exp_mul hd ht hc
  apply lp.ext
  funext ⟨s, b⟩
  rw [expNegD_stdBasis_apply (dimPair_nonneg s₀ hd hlam) ht]
  cases b
  · rw [dimPair_false, realVec_apply_false hc, realVec_apply_false hc']
    push_cast
    rfl
  · rw [realVec_apply_true, realVec_apply_true, mul_zero]

/-- The energy of `realVec c` is `∑ₛ d(s) c(s)²`. -/
theorem hasSum_energy_realVec (s₀ : S) (d : S → ℝ) (lam : ℝ) {c : S → ℝ}
    (hc : Summable (fun s => c s ^ 2)) {E : ℝ} (h : HasSum (fun s => d s * c s ^ 2) E) :
    HasSum (fun i => dimPair s₀ d lam i * ‖⟪stdBasis (S × Bool) i, realVec c⟫_ℂ‖ ^ 2) E := by
  refine hasSum_energy_of_sheet s₀ d lam (realVec_apply_true c) ?_
  simpa only [realVec_apply_false hc, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-- The energy of `realVec c` is `∑ₛ d(s) c(s)²` (`tsum` form). -/
theorem tsum_energy_realVec (s₀ : S) (d : S → ℝ) (lam : ℝ) {c : S → ℝ}
    (hc : Summable (fun s => c s ^ 2)) :
    ∑' i, dimPair s₀ d lam i * ‖⟪stdBasis (S × Bool) i, realVec c⟫_ℂ‖ ^ 2
      = ∑' s, d s * c s ^ 2 := by
  rw [tsum_energy_of_sheet s₀ d lam (realVec_apply_true c)]
  simp only [realVec_apply_false hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The energy law of `rot` for the vectors `realVec c`, in the exact shape of the field
`BoundaryFlow.mobius` (Eq. (S2)). -/
theorem rot_symm_energy_realVec {s₀ : S} {d : S → ℝ} (hd0 : d s₀ = 0) (lam : ℝ) {c : S → ℝ}
    (hc : Summable (fun s => c s ^ 2)) (hE : Summable (fun s => d s * c s ^ 2)) :
    HasSum
      (fun i => dimPair s₀ d lam i
        * ‖⟪stdBasis (S × Bool) i, (rot s₀).symm (realVec c)⟫_ℂ‖ ^ 2)
      (lam * ∑' i, dimPair s₀ d lam i * ‖⟪stdBasis (S × Bool) i, realVec c⟫_ℂ‖ ^ 2) :=
  rot_symm_energy hd0 lam (realVec_apply_true c)
    (hasSum_energy_realVec s₀ d lam hc hE.hasSum).summable

/-! ### Reflection positivity in the doubled model -/

/-- Reflection positivity of the model amplitude on the doubled space, in the exact shape of the
field `BoundaryFlow.rp`: with vacuum `Ω = stdBasis (s₀, false)`, reflection `Θ = conjOp`,
transfer operator `A = e^{-aD} (rot s₀) e^{-ℓD}` and the state `ψ = realVec c` with positive
vacuum component `c s₀`, the number `⟨ψ|P(Θv, v)⟩` is real and nonnegative for every `v`,
provided `‖e^{-aD}ψ‖² ≤ M c(s₀)²`. -/
theorem fakeP_rp_realVec (s₀ : S) {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) (hd0 : d s₀ = 0) {lam : ℝ}
    (hlam : 1 ≤ lam) {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) {c : S → ℝ}
    (hc : Summable (fun s => c s ^ 2)) (hc0 : 0 < c s₀) {M : ℝ}
    (hM : ‖realVec (fun s => Real.exp (-(a * d s)) * c s)‖ ^ 2 ≤ M * c s₀ ^ 2)
    (v : PairSpace S) :
    0 ≤ (⟪realVec c, fakeP (stdBasis (S × Bool) (s₀, false)) (conjOp (S × Bool))
        (transferOp (stdBasis (S × Bool)) (dimPair s₀ d lam) (rot s₀) a ℓ) M
        (conjOp (S × Bool) v) v⟫_ℂ).re ∧
      (⟪realVec c, fakeP (stdBasis (S × Bool) (s₀, false)) (conjOp (S × Bool))
        (transferOp (stdBasis (S × Bool)) (dimPair s₀ d lam) (rot s₀) a ℓ) M
        (conjOp (S × Bool) v) v⟫_ℂ).im = 0 := by
  have hΔ := dimPair_nonneg s₀ hd hlam
  refine fakeP_rp (conjOp_stdBasis _) conjOp_conjOp
    (transferOp_vac (stdBasis (S × Bool)) hΔ ha hℓ (dimPair_vac hd0 lam) (rot_vac s₀))
    (transferOp_conjOp _ (conjOp_rot s₀) a ℓ) (conjOp_realVec c) hc0
    (inner_realVec_stdBasis_false hc s₀) ?_ v
  have h1 := norm_adjoint_transferOp_apply_le (stdBasis (S × Bool)) hΔ (rot s₀) ha hℓ (realVec c)
  rw [expNegD_realVec s₀ hd hlam ha hc] at h1
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hM

end Pair

end ImpurityBound.Model.FreeBoson

import Mathlib

/-!
# Möbius covariance of the mean scaling dimension, Eq. (S2)

This file formalizes the last paragraph of Sec. S3 of the paper
"Bulk Entanglement Bounds Quantum Impurity Entropy from Below":

> After filling one hole, parametrize the other by `z ↦ m(rz)`, `m(z) = (z + z₀)/(1 + z̄₀ z)`,
> where `0 < r < 1` and `|z₀| < 1`.  Its transfer operator is `U r^D`, with `U` implementing `m`.
> [...]  Time translation along the boundary gives `(L₀ - L̄₀)|ψ_u⟩ = 0`, so `L_{±1}` and
> `L̄_{±1}` have zero expectation in `ψ_u`.  Conjugating `D` by `U` then gives
> `⟨D⟩_{U†ψ_u} = λ ⟨D⟩_{ψ_u}`, `λ = (1 + |z₀|²)/(1 - |z₀|²)`.  (S2)

The argument has three steps, each of which is a theorem below.

1. **The `sl(2)` computation** (`adjoint_action_L0`).  The disk automorphism `m` is the Möbius
   action of the matrix `g = !![1, z₀; z̄₀, 1]` (`mobiusAct_diskAutMatrix`), the dilation
   `z ↦ e^t z` is the Möbius action of `exp (t • diag(1/2, -1/2))`
   (`exp_smul_L0`, `mobiusAct_dilationMatrix`), so `diag(1/2, -1/2)` is the matrix represented by
   `L₀`, and
   `g diag(1/2,-1/2) g⁻¹ = λ diag(1/2,-1/2) - z₀/(1-|z₀|²) E₁₂ + z̄₀/(1-|z₀|²) E₂₁`
   with `λ = (1 + |z₀|²)/(1 - |z₀|²)` (`mobiusLam`).  The off-diagonal matrices `E₁₂`, `E₂₁` have
   `ad L₀`-weights `+1` and `-1` (`sl2_comm_L0_E12`, `sl2_comm_L0_E21`): they are represented by
   `L₋₁` and (minus) `L₁`.
2. **Selection rule** (`expectation_eq_zero_of_weight`).  If `J` is symmetric, `[J, A] = κ A`
   with `κ ≠ 0` and `J ψ = 0`, then `⟨ψ|A|ψ⟩ = 0`.  With `J = L₀ - L̄₀` this is the sentence
   "so `L_{±1}` and `L̄_{±1}` have zero expectation in `ψ_u`".
3. **Eq. (S2)** (`mobius_expectation`): if `U D U⁻¹ = λ D + α L₁ + β L₋₁ + α' L̄₁ + β' L̄₋₁` on an
   invariant domain `V` and `(L₀ - L̄₀) ψ = 0`, then `⟨U⁻¹ψ|D|U⁻¹ψ⟩ = λ ⟨ψ|D|ψ⟩`.

Steps 1 and 3 are combined in `mobius_expectation_of_sl2_rep`, which is Eq. (S2) with the
explicit value of `λ`: there the hypothesis on `U` is the covariance
`U ρ(L₀) U⁻¹ = ρ(g L₀ g⁻¹)` of a representation `ρ` of `sl(2)` (this is what "`U` implements `m`"
means at the level of the generators).

Finally, `mobius_energy_hasSum` and `mobius_energy_hasSum_of_sl2_rep` restate the conclusion as
a statement about the spectral sums `∑ᵢ Δᵢ |⟨bᵢ|φ⟩|²` in a Hilbert basis of eigenvectors of `D`.
This is literally the form of the hypothesis `BoundaryFlow.mobius` (physical input P7 of the
blueprint) in `ImpurityBound/Core/Setup.lean`.  That file does not import this one: the present
file is the justification of the hypothesis, reducing it to the more primitive
representation-theoretic facts listed under "Trust boundary" below.

Both orientations of the automorphism give the same factor (`mobiusLam_neg`), as do the
holomorphic and the antiholomorphic sector (`mobiusLam_conj`, `adjoint_action_L0_conj`), so it is
immaterial whether `U` or `U†` is said to implement `m`, and `D = L₀ + L̄₀` is rescaled by a
single `λ`.

## Main statements

* `adjoint_action_L0` (interface), `adjoint_action_L0_of_norm_ne_one`, `adjoint_action_L0_conj`,
  `conj_exp_smul_L0` (the same statement for the one-parameter groups).
* `mobiusAct`, `mobiusAct_mul`, `mobiusAct_diskAutMatrix`, `mobiusAct_dilationMatrix`,
  `mobiusAct_diskAutMatrix_mul_dilationMatrix` (`z ↦ m(rz)`), `exp_smul_L0`,
  `norm_mobiusAct_diskAutMatrix_lt_one`, `mobiusAct_diskAutMatrix_neg_cancel` (`m` is an
  automorphism of the unit disk), `sl2_comm_L0_E12`, `sl2_comm_L0_E21`, `sl2_comm_E21_E12`.
* `mobiusLam`, `one_le_mobiusLam`, `mobiusLam_conj`, `mobiusLam_neg`.
* `expectation_eq_zero_of_weight` (interface).
* `mobius_expectation` (interface), `mobius_expectation_real_smul`,
  `mobius_expectation_normalized`, `mobius_expectation_of_sl2_rep`.
* `hasSum_energy_of_diagonal`, `inner_basis_apply_of_eigenbasis`,
  `hasSum_energy_symm_of_expectation`, `mobius_energy_hasSum`,
  `mobius_energy_hasSum_of_sl2_rep`.

## Trust boundary

The operators `L₀, L_{±1}, L̄₀, L̄_{±1}` are unbounded.  As in the paper ("the strip state has
finite energy moments after propagation through a positive distance") we work on an invariant
domain: a complex inner product space `V` (not assumed complete) on which the six operators act
as linear maps, which is mapped to itself by `U`, and which contains the state `ψ_u`.  That the
bulk state space of a unitary CFT carries such a structure, and that `U` acts on the generators
through the adjoint action of `g`, are properties of the (projective) unitary representation of
the Möbius group; they are hypotheses of the theorems of this file, not derived here.

No statement of the blueprint was weakened.  `adjoint_action_L0` is stated with the hypothesis
`‖z₀‖ < 1` of the blueprint; the general version `adjoint_action_L0_of_norm_ne_one` only needs
`‖z₀‖ ≠ 1`.

Inner products follow Mathlib's convention (`⟪x, y⟫_ℂ` is conjugate-linear in `x`).
-/

open scoped InnerProductSpace ComplexConjugate

namespace ImpurityBound

/-! ## Step 1: the `sl(2)` computation -/

section Matrices

/-- The factor `λ = (1 + |z₀|²)/(1 - |z₀|²)` of Eq. (S2). -/
noncomputable def mobiusLam (z₀ : ℂ) : ℝ := (1 + ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2)

theorem mobiusLam_def (z₀ : ℂ) : mobiusLam z₀ = (1 + ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) := rfl

@[simp] theorem mobiusLam_zero : mobiusLam 0 = 1 := by simp [mobiusLam]

@[simp] theorem mobiusLam_conj (z₀ : ℂ) : mobiusLam (conj z₀) = mobiusLam z₀ := by
  simp [mobiusLam]

@[simp] theorem mobiusLam_neg (z₀ : ℂ) : mobiusLam (-z₀) = mobiusLam z₀ := by
  simp [mobiusLam]

/-- `λ ≥ 1` for a disk automorphism (`|z₀| < 1`). -/
theorem one_le_mobiusLam {z₀ : ℂ} (hz : ‖z₀‖ < 1) : 1 ≤ mobiusLam z₀ := by
  have h : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  rw [mobiusLam, le_div_iff₀ h]
  nlinarith [sq_nonneg ‖z₀‖]

/-- `1 - |z₀|² ≠ 0` (as a complex number) when `|z₀| ≠ 1`. -/
theorem diskAut_one_sub_norm_sq_ne_zero {z₀ : ℂ} (hz : ‖z₀‖ ≠ 1) : (1 : ℂ) - (‖z₀‖ : ℂ) ^ 2 ≠ 0 := by
  have h1 : (1 : ℝ) - ‖z₀‖ ^ 2 ≠ 0 := by
    intro h
    have h2 : ‖z₀‖ ^ 2 = 1 ^ 2 := by linarith
    exact hz ((pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h2)
  exact_mod_cast h1

/-- The Möbius (fractional linear) action of a `2 × 2` complex matrix on a complex number,
`!![a, b; c, d] · z = (a z + b)/(c z + d)` (junk value `0` at the pole). -/
noncomputable def mobiusAct (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1)

@[simp] theorem mobiusAct_one (z : ℂ) : mobiusAct 1 z = z := by
  simp [mobiusAct]

/-- The Möbius action is a (partial) group action: `(M N) · z = M · (N · z)` away from the pole
of `N`. -/
theorem mobiusAct_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (h : N 1 0 * z + N 1 1 ≠ 0) :
    mobiusAct (M * N) z = mobiusAct M (mobiusAct N z) := by
  simp only [mobiusAct, Matrix.mul_apply, Fin.sum_univ_two]
  have key : (N 0 0 * z + N 0 1) / (N 1 0 * z + N 1 1) * (N 1 0 * z + N 1 1)
      = N 0 0 * z + N 0 1 := div_mul_cancel₀ _ h
  have e1 : M 0 0 * ((N 0 0 * z + N 0 1) / (N 1 0 * z + N 1 1)) + M 0 1
      = ((M 0 0 * N 0 0 + M 0 1 * N 1 0) * z + (M 0 0 * N 0 1 + M 0 1 * N 1 1))
        / (N 1 0 * z + N 1 1) := by
    rw [eq_div_iff h]; linear_combination M 0 0 * key
  have e2 : M 1 0 * ((N 0 0 * z + N 0 1) / (N 1 0 * z + N 1 1)) + M 1 1
      = ((M 1 0 * N 0 0 + M 1 1 * N 1 0) * z + (M 1 0 * N 0 1 + M 1 1 * N 1 1))
        / (N 1 0 * z + N 1 1) := by
    rw [eq_div_iff h]; linear_combination M 1 0 * key
  rw [e1, e2, div_div_div_cancel_right₀ h]

/-- Proportional matrices have the same Möbius action. -/
theorem mobiusAct_smul {c : ℂ} (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    mobiusAct (c • M) z = mobiusAct M z := by
  simp only [mobiusAct, Matrix.smul_apply, smul_eq_mul]
  rw [show c * M 0 0 * z + c * M 0 1 = c * (M 0 0 * z + M 0 1) by ring,
    show c * M 1 0 * z + c * M 1 1 = c * (M 1 0 * z + M 1 1) by ring, mul_div_mul_left _ _ hc]

/-- The matrix `g = !![1, z₀; z̄₀, 1]` acts on the complex plane as the disk automorphism
`m(z) = (z + z₀)/(1 + z̄₀ z)` of Sec. S3. -/
theorem mobiusAct_diskAutMatrix (z₀ z : ℂ) :
    mobiusAct !![1, z₀; conj z₀, 1] z = (z + z₀) / (1 + conj z₀ * z) := by
  simp [mobiusAct, add_comm]

/-- `m(0) = z₀`: the automorphism moves the centre of the disk to `z₀`. -/
theorem mobiusAct_diskAutMatrix_zero (z₀ : ℂ) : mobiusAct !![1, z₀; conj z₀, 1] 0 = z₀ := by
  simp [mobiusAct_diskAutMatrix]

/-- The elementary identity `|1 + z̄₀ z|² - |z + z₀|² = (1 - |z|²)(1 - |z₀|²)`. -/
theorem norm_sq_sub_norm_sq_diskAut (z₀ z : ℂ) :
    ‖1 + conj z₀ * z‖ ^ 2 - ‖z + z₀‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖z₀‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

/-- `m` maps the open unit disk into itself. -/
theorem norm_mobiusAct_diskAutMatrix_lt_one {z₀ z : ℂ} (hz₀ : ‖z₀‖ < 1) (hz : ‖z‖ < 1) :
    ‖mobiusAct !![1, z₀; conj z₀, 1] z‖ < 1 := by
  rw [mobiusAct_diskAutMatrix]
  have key := norm_sq_sub_norm_sq_diskAut z₀ z
  have hpos : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖z₀‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg z, norm_nonneg z₀]
  have hlt : ‖z + z₀‖ < ‖1 + conj z₀ * z‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hden : 0 < ‖1 + conj z₀ * z‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  rw [norm_div, div_lt_one hden]
  exact hlt

/-- `m` maps the unit circle to itself. -/
theorem norm_mobiusAct_diskAutMatrix_eq_one {z₀ z : ℂ} (hz₀ : ‖z₀‖ < 1) (hz : ‖z‖ = 1) :
    ‖mobiusAct !![1, z₀; conj z₀, 1] z‖ = 1 := by
  rw [mobiusAct_diskAutMatrix]
  have key := norm_sq_sub_norm_sq_diskAut z₀ z
  rw [hz] at key
  have heq : ‖z + z₀‖ = ‖1 + conj z₀ * z‖ := by
    have h2 : ‖z + z₀‖ ^ 2 = ‖1 + conj z₀ * z‖ ^ 2 := by linarith
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have hden : ‖1 + conj z₀ * z‖ ≠ 0 := by
    intro h0
    have h1 : ‖conj z₀ * z‖ < 1 := by
      rw [norm_mul, hz, mul_one, RCLike.norm_conj]; exact hz₀
    have h2 : ‖(1 : ℂ)‖ - ‖conj z₀ * z‖ ≤ ‖1 + conj z₀ * z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(conj z₀ * z))
      simpa [sub_neg_eq_add] using this
    rw [h0, norm_one] at h2
    linarith
  rw [norm_div, heq, div_self hden]

/-- The determinant of `g = !![1, z₀; z̄₀, 1]` is `1 - |z₀|²`. -/
theorem det_diskAutMatrix (z₀ : ℂ) :
    (!![1, z₀; conj z₀, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 - (‖z₀‖ : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two_of, Complex.mul_conj']
  ring

/-- The inverse of `g = !![1, z₀; z̄₀, 1]`. -/
theorem inv_diskAutMatrix (z₀ : ℂ) :
    (!![1, z₀; conj z₀, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
      = (1 - (‖z₀‖ : ℂ) ^ 2)⁻¹ • !![1, -z₀; -conj z₀, 1] := by
  rw [Matrix.inv_def, det_diskAutMatrix, Ring.inverse_eq_inv', Matrix.adjugate_fin_two_of]

/-- `g = !![1, z₀; z̄₀, 1]` is invertible when `|z₀| ≠ 1`. -/
theorem isUnit_diskAutMatrix {z₀ : ℂ} (hz : ‖z₀‖ ≠ 1) :
    IsUnit (!![1, z₀; conj z₀, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_diskAutMatrix, isUnit_iff_ne_zero]
  exact diskAut_one_sub_norm_sq_ne_zero hz

/-- `m_{-z₀}` inverts `m_{z₀}` on the closed unit disk; together with
`norm_mobiusAct_diskAutMatrix_lt_one` this shows that `m` is a bijection of the open unit disk
(a disk automorphism). -/
theorem mobiusAct_diskAutMatrix_neg_cancel {z₀ z : ℂ} (hz₀ : ‖z₀‖ < 1) (hz : ‖z‖ ≤ 1) :
    mobiusAct !![1, -z₀; conj (-z₀), 1] (mobiusAct !![1, z₀; conj z₀, 1] z) = z := by
  have hden : (!![1, z₀; conj z₀, 1] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z
      + (!![1, z₀; conj z₀, 1] : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    intro h0
    have h1 : ‖conj z₀ * z‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      calc ‖z₀‖ * ‖z‖ ≤ ‖z₀‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hz₀
    have h2 : conj z₀ * z = -1 := by linear_combination h0
    rw [h2, norm_neg, norm_one] at h1
    exact lt_irrefl _ h1
  have hprod : (!![1, -z₀; conj (-z₀), 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, z₀; conj z₀, 1]
      = (1 - (‖z₀‖ : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h3 : (‖z₀‖ : ℂ) ^ 2 = z₀ * conj z₀ := (Complex.mul_conj' z₀).symm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h3] <;> ring
  rw [← mobiusAct_mul _ _ _ hden, hprod, mobiusAct_smul (diskAut_one_sub_norm_sq_ne_zero hz₀.ne),
    mobiusAct_one]

/-- The matrix `!![e^{t/2}, 0; 0, e^{-t/2}]` acts as the dilation `z ↦ e^t z`. -/
theorem mobiusAct_dilationMatrix (t z : ℂ) :
    mobiusAct !![Complex.exp (t / 2), 0; 0, Complex.exp (-(t / 2))] z = Complex.exp t * z := by
  simp only [mobiusAct, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add]
  rw [Complex.exp_neg, div_inv_eq_mul, mul_right_comm, ← Complex.exp_add, add_halves]

/-- Real-parameter form of `mobiusAct_dilationMatrix`: `!![e^{t/2}, 0; 0, e^{-t/2}]` acts as the
dilation `z ↦ e^t z` (`r = e^t` in `r^D`). -/
theorem mobiusAct_dilationMatrix_real (t : ℝ) (z : ℂ) :
    mobiusAct !![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-(t / 2)) : ℂ)] z
      = (Real.exp t : ℂ) * z := by
  have h := mobiusAct_dilationMatrix (t : ℂ) z
  push_cast
  exact h

/-- The parametrization `z ↦ m(r z)` of the remaining hole in Sec. S3 (`r = e^t`) is the Möbius
action of the product `g · diag(e^{t/2}, e^{-t/2})`; correspondingly its transfer operator is the
product `U r^D` of the operators implementing the two factors. -/
theorem mobiusAct_diskAutMatrix_mul_dilationMatrix (z₀ t z : ℂ) :
    mobiusAct (!![1, z₀; conj z₀, 1] * !![Complex.exp (t / 2), 0; 0, Complex.exp (-(t / 2))]) z
      = (Complex.exp t * z + z₀) / (1 + conj z₀ * (Complex.exp t * z)) := by
  rw [mobiusAct_mul, mobiusAct_dilationMatrix, mobiusAct_diskAutMatrix]
  simp [Complex.exp_ne_zero]

/-- `exp (t • diag(1/2, -1/2)) = diag(e^{t/2}, e^{-t/2})`: the matrix `diag(1/2, -1/2)` generates
the dilations `z ↦ e^t z` (see `mobiusAct_dilationMatrix`).  It is therefore the matrix that is
represented by `L₀` (and by `L̄₀` in the antiholomorphic sector), `r^D = r^{L₀ + L̄₀}` being the
operator implementing the dilation by `r`. -/
theorem exp_smul_L0 (t : ℂ) :
    NormedSpace.exp (t • (!![1/2, 0; 0, -1/2] : Matrix (Fin 2) (Fin 2) ℂ))
      = !![Complex.exp (t / 2), 0; 0, Complex.exp (-(t / 2))] := by
  have h : t • (!![1/2, 0; 0, -1/2] : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.diagonal ![t / 2, -(t / 2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [h, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- `[L₀, E₁₂] = E₁₂`: the raising matrix has `ad L₀`-weight `+1`, like `L₋₁`
(`[L₀, L₋₁] = L₋₁`). -/
theorem sl2_comm_L0_E12 :
    (!![1/2, 0; 0, -1/2] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0]
        - !![0, 1; 0, 0] * !![1/2, 0; 0, -1/2] = !![0, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `[L₀, E₂₁] = -E₂₁`: the lowering matrix has `ad L₀`-weight `-1`, like `L₁`
(`[L₀, L₁] = -L₁`). -/
theorem sl2_comm_L0_E21 :
    (!![1/2, 0; 0, -1/2] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 1, 0]
        - !![0, 0; 1, 0] * !![1/2, 0; 0, -1/2] = -!![0, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `[-E₂₁, E₁₂] = 2 L₀`, i.e. `[L₁, L₋₁] = 2 L₀` for `L₁ ↔ -E₂₁`, `L₋₁ ↔ E₁₂`. -/
theorem sl2_comm_E21_E12 :
    (-!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0]
        - !![0, 1; 0, 0] * (-!![0, 0; 1, 0]) = (2 : ℂ) • !![1/2, 0; 0, -1/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- General form of `adjoint_action_L0` (only `|z₀| ≠ 1` is needed). -/
theorem adjoint_action_L0_of_norm_ne_one (z₀ : ℂ) (hz : ‖z₀‖ ≠ 1) :
    (!![1, z₀; conj z₀, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1/2, 0; 0, -1/2]
        * (!![1, z₀; conj z₀, 1])⁻¹
      = (mobiusLam z₀ : ℂ) • (!![1/2, 0; 0, -1/2] : Matrix (Fin 2) (Fin 2) ℂ)
        + (-z₀ / (1 - (‖z₀‖ : ℂ) ^ 2)) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
        + (conj z₀ / (1 - (‖z₀‖ : ℂ) ^ 2)) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h3 : (‖z₀‖ : ℂ) ^ 2 = z₀ * conj z₀ := (Complex.mul_conj' z₀).symm
  have h2 : (1 : ℂ) - z₀ * conj z₀ ≠ 0 := by rw [← h3]; exact diskAut_one_sub_norm_sq_ne_zero hz
  rw [inv_diskAutMatrix, mobiusLam]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h3] <;> field_simp <;> ring

/-- **The `sl(2)` computation behind Eq. (S2).**  For `|z₀| < 1` let `g = !![1, z₀; z̄₀, 1]` be
the matrix of the disk automorphism `m(z) = (z + z₀)/(1 + z̄₀ z)` and let `diag(1/2, -1/2)` be
the generator of dilations (the matrix represented by `L₀`).  Then
`g diag(1/2,-1/2) g⁻¹ = λ diag(1/2,-1/2) - z₀/(1-|z₀|²) E₁₂ + z̄₀/(1-|z₀|²) E₂₁`,
`λ = (1 + |z₀|²)/(1 - |z₀|²)`.  The off-diagonal matrices `E₁₂ = !![0,1;0,0]` and
`E₂₁ = !![0,0;1,0]` are represented by `L₋₁` and `-L₁`. -/
theorem adjoint_action_L0 (z₀ : ℂ) (hz : ‖z₀‖ < 1) :
    (!![1, z₀; conj z₀, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1/2, 0; 0, -1/2]
        * (!![1, z₀; conj z₀, 1])⁻¹
      = (mobiusLam z₀ : ℂ) • (!![1/2, 0; 0, -1/2] : Matrix (Fin 2) (Fin 2) ℂ)
        + (-z₀ / (1 - (‖z₀‖ : ℂ) ^ 2)) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
        + (conj z₀ / (1 - (‖z₀‖ : ℂ) ^ 2)) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) :=
  adjoint_action_L0_of_norm_ne_one z₀ hz.ne

/-- The antiholomorphic counterpart of `adjoint_action_L0`: the coordinate `z̄` transforms with
the complex-conjugate matrix `ḡ = !![1, z̄₀; z₀, 1]`, and the factor `λ` is the same. -/
theorem adjoint_action_L0_conj (z₀ : ℂ) (hz : ‖z₀‖ < 1) :
    (!![1, conj z₀; z₀, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1/2, 0; 0, -1/2]
        * (!![1, conj z₀; z₀, 1])⁻¹
      = (mobiusLam z₀ : ℂ) • (!![1/2, 0; 0, -1/2] : Matrix (Fin 2) (Fin 2) ℂ)
        + (-conj z₀ / (1 - (‖z₀‖ : ℂ) ^ 2)) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
        + (z₀ / (1 - (‖z₀‖ : ℂ) ^ 2)) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := adjoint_action_L0 (conj z₀) (by rwa [RCLike.norm_conj])
  simpa only [Complex.conj_conj, mobiusLam_conj, RCLike.norm_conj] using h

/-- Group-level form of `adjoint_action_L0`: conjugating the dilation flow
`exp (t • diag(1/2,-1/2))` (i.e. `z ↦ e^t z`) by the disk automorphism `g` gives the
one-parameter group generated by `λ diag(1/2,-1/2) - z₀/(1-|z₀|²) E₁₂ + z̄₀/(1-|z₀|²) E₂₁`. -/
theorem conj_exp_smul_L0 (z₀ : ℂ) (hz : ‖z₀‖ < 1) (t : ℂ) :
    (!![1, z₀; conj z₀, 1] : Matrix (Fin 2) (Fin 2) ℂ)
        * NormedSpace.exp (t • (!![1/2, 0; 0, -1/2] : Matrix (Fin 2) (Fin 2) ℂ))
        * (!![1, z₀; conj z₀, 1])⁻¹
      = NormedSpace.exp (t • ((mobiusLam z₀ : ℂ) • (!![1/2, 0; 0, -1/2] : Matrix (Fin 2) (Fin 2) ℂ)
        + (-z₀ / (1 - (‖z₀‖ : ℂ) ^ 2)) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
        + (conj z₀ / (1 - (‖z₀‖ : ℂ) ^ 2)) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ))) := by
  rw [← adjoint_action_L0 z₀ hz, ← Matrix.exp_conj _ _ (isUnit_diskAutMatrix hz.ne),
    Matrix.mul_smul, Matrix.smul_mul]

end Matrices

/-! ## Step 2: the selection rule -/

section Expectation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Selection rule.**  Let `J` be a symmetric operator on a complex inner product space `V`
(the invariant dense domain), let `A` have nonzero weight `κ` under `J`, `[J, A] = κ A`, and let
`J ψ = 0`.  Then `⟨ψ|A|ψ⟩ = 0`.

Paper, Sec. S3: "Time translation along the boundary gives `(L₀ - L̄₀)|ψ_u⟩ = 0`, so `L_{±1}` and
`L̄_{±1}` have zero expectation in `ψ_u`" (`J = L₀ - L̄₀`, `κ = ∓1` resp. `±1`). -/
theorem expectation_eq_zero_of_weight (J A : V →ₗ[ℂ] V) (hJ : J.IsSymmetric)
    {κ : ℂ} (hκ : κ ≠ 0) (hJA : J ∘ₗ A - A ∘ₗ J = κ • A) {ψ : V} (hψ : J ψ = 0) :
    ⟪ψ, A ψ⟫_ℂ = 0 := by
  have h1 : J (A ψ) = κ • A ψ := by
    have := congrArg (fun T : V →ₗ[ℂ] V => T ψ) hJA
    simpa [hψ] using this
  have h2 : ⟪ψ, J (A ψ)⟫_ℂ = 0 := by
    rw [← hJ ψ (A ψ), hψ, inner_zero_left]
  rw [h1, inner_smul_right] at h2
  exact (mul_eq_zero.mp h2).resolve_left hκ

/-- The commutator with a difference is the difference of the commutators. -/
theorem linearMap_commutator_sub (J J' A : V →ₗ[ℂ] V) :
    (J - J') ∘ₗ A - A ∘ₗ (J - J') = (J ∘ₗ A - A ∘ₗ J) - (J' ∘ₗ A - A ∘ₗ J') := by
  rw [LinearMap.sub_comp, LinearMap.comp_sub]; abel

/-! ## Step 3: Eq. (S2) -/

/-- **Eq. (S2), abstract form.**  `V` is the invariant domain; `L0, L1, Lm1` (`= L₀, L₁, L₋₁`)
and `Lb0, Lb1, Lbm1` (`= L̄₀, L̄₁, L̄₋₁`) are linear operators on `V` with `L₀`, `L̄₀` symmetric,
`[L₀, L₁] = -L₁`, `[L₀, L₋₁] = L₋₁`, the same for the barred operators, and `L₀` commuting with
`L̄_{±1}`, `L̄₀` with `L_{±1}`.  `U` is a unitary of `V` such that, with `D = L₀ + L̄₀`,
`U D U⁻¹ = λ D + α L₁ + β L₋₁ + α' L̄₁ + β' L̄₋₁` (`λ` real), and `ψ` is rotation invariant,
`L₀ ψ = L̄₀ ψ`.  Then `⟨U⁻¹ψ| D |U⁻¹ψ⟩ = λ ⟨ψ| D |ψ⟩`.

(The vectors need not be normalised; as `U` is unitary the same identity holds for the normalised
expectation values, see `mobius_expectation_normalized`.) -/
theorem mobius_expectation (L0 L1 Lm1 Lb0 Lb1 Lbm1 : V →ₗ[ℂ] V)
    (hL0 : L0.IsSymmetric) (hLb0 : Lb0.IsSymmetric)
    (h1 : L0 ∘ₗ L1 - L1 ∘ₗ L0 = -L1) (hm1 : L0 ∘ₗ Lm1 - Lm1 ∘ₗ L0 = Lm1)
    (hb1 : Lb0 ∘ₗ Lb1 - Lb1 ∘ₗ Lb0 = -Lb1) (hbm1 : Lb0 ∘ₗ Lbm1 - Lbm1 ∘ₗ Lb0 = Lbm1)
    (c1 : L0 ∘ₗ Lb1 = Lb1 ∘ₗ L0) (cm1 : L0 ∘ₗ Lbm1 = Lbm1 ∘ₗ L0)
    (cb1 : Lb0 ∘ₗ L1 = L1 ∘ₗ Lb0) (cbm1 : Lb0 ∘ₗ Lm1 = Lm1 ∘ₗ Lb0)
    (U : V ≃ₗᵢ[ℂ] V) (lam : ℝ) (α β α' β' : ℂ)
    (hU : ∀ x, U ((L0 + Lb0) (U.symm x))
      = (lam : ℂ) • (L0 + Lb0) x + α • L1 x + β • Lm1 x + α' • Lb1 x + β' • Lbm1 x)
    (ψ : V) (hψ : L0 ψ = Lb0 ψ) :
    ⟪U.symm ψ, (L0 + Lb0) (U.symm ψ)⟫_ℂ = lam * ⟪ψ, (L0 + Lb0) ψ⟫_ℂ := by
  have hJ : (L0 - Lb0).IsSymmetric := hL0.sub hLb0
  have hJψ : (L0 - Lb0) ψ = 0 := by simp [hψ]
  have e1 : ⟪ψ, L1 ψ⟫_ℂ = 0 := by
    refine expectation_eq_zero_of_weight (L0 - Lb0) L1 hJ (κ := -1) (by norm_num) ?_ hJψ
    rw [linearMap_commutator_sub, h1, cb1, sub_self, sub_zero, neg_one_smul]
  have e2 : ⟪ψ, Lm1 ψ⟫_ℂ = 0 := by
    refine expectation_eq_zero_of_weight (L0 - Lb0) Lm1 hJ (κ := 1) one_ne_zero ?_ hJψ
    rw [linearMap_commutator_sub, hm1, cbm1, sub_self, sub_zero, one_smul]
  have e3 : ⟪ψ, Lb1 ψ⟫_ℂ = 0 := by
    refine expectation_eq_zero_of_weight (L0 - Lb0) Lb1 hJ (κ := 1) one_ne_zero ?_ hJψ
    rw [linearMap_commutator_sub, hb1, c1, sub_self, zero_sub, neg_neg, one_smul]
  have e4 : ⟪ψ, Lbm1 ψ⟫_ℂ = 0 := by
    refine expectation_eq_zero_of_weight (L0 - Lb0) Lbm1 hJ (κ := -1) (by norm_num) ?_ hJψ
    rw [linearMap_commutator_sub, hbm1, cm1, sub_self, zero_sub, neg_one_smul]
  rw [U.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, hU]
  simp only [inner_add_right, inner_smul_right, e1, e2, e3, e4, mul_zero, add_zero]

/-- `mobius_expectation` with the real factor `λ` acting on vectors by real scalar
multiplication, `lam • (L0 + Lb0) x` with `lam : ℝ` (the literal form of the blueprint). -/
theorem mobius_expectation_real_smul (L0 L1 Lm1 Lb0 Lb1 Lbm1 : V →ₗ[ℂ] V)
    (hL0 : L0.IsSymmetric) (hLb0 : Lb0.IsSymmetric)
    (h1 : L0 ∘ₗ L1 - L1 ∘ₗ L0 = -L1) (hm1 : L0 ∘ₗ Lm1 - Lm1 ∘ₗ L0 = Lm1)
    (hb1 : Lb0 ∘ₗ Lb1 - Lb1 ∘ₗ Lb0 = -Lb1) (hbm1 : Lb0 ∘ₗ Lbm1 - Lbm1 ∘ₗ Lb0 = Lbm1)
    (c1 : L0 ∘ₗ Lb1 = Lb1 ∘ₗ L0) (cm1 : L0 ∘ₗ Lbm1 = Lbm1 ∘ₗ L0)
    (cb1 : Lb0 ∘ₗ L1 = L1 ∘ₗ Lb0) (cbm1 : Lb0 ∘ₗ Lm1 = Lm1 ∘ₗ Lb0)
    (U : V ≃ₗᵢ[ℂ] V) (lam : ℝ) (α β α' β' : ℂ)
    (hU : ∀ x, U ((L0 + Lb0) (U.symm x))
      = lam • (L0 + Lb0) x + α • L1 x + β • Lm1 x + α' • Lb1 x + β' • Lbm1 x)
    (ψ : V) (hψ : L0 ψ = Lb0 ψ) :
    ⟪U.symm ψ, (L0 + Lb0) (U.symm ψ)⟫_ℂ = lam * ⟪ψ, (L0 + Lb0) ψ⟫_ℂ :=
  mobius_expectation L0 L1 Lm1 Lb0 Lb1 Lbm1 hL0 hLb0 h1 hm1 hb1 hbm1 c1 cm1 cb1 cbm1 U lam
    α β α' β' (fun x => by rw [hU x, Complex.coe_smul]) ψ hψ

/-- Eq. (S2) for the normalised expectation values `⟨D⟩_φ = ⟨φ|D|φ⟩/‖φ‖²`:
`⟨D⟩_{U†ψ} = λ ⟨D⟩_ψ` (same hypotheses as `mobius_expectation`). -/
theorem mobius_expectation_normalized (L0 L1 Lm1 Lb0 Lb1 Lbm1 : V →ₗ[ℂ] V)
    (hL0 : L0.IsSymmetric) (hLb0 : Lb0.IsSymmetric)
    (h1 : L0 ∘ₗ L1 - L1 ∘ₗ L0 = -L1) (hm1 : L0 ∘ₗ Lm1 - Lm1 ∘ₗ L0 = Lm1)
    (hb1 : Lb0 ∘ₗ Lb1 - Lb1 ∘ₗ Lb0 = -Lb1) (hbm1 : Lb0 ∘ₗ Lbm1 - Lbm1 ∘ₗ Lb0 = Lbm1)
    (c1 : L0 ∘ₗ Lb1 = Lb1 ∘ₗ L0) (cm1 : L0 ∘ₗ Lbm1 = Lbm1 ∘ₗ L0)
    (cb1 : Lb0 ∘ₗ L1 = L1 ∘ₗ Lb0) (cbm1 : Lb0 ∘ₗ Lm1 = Lm1 ∘ₗ Lb0)
    (U : V ≃ₗᵢ[ℂ] V) (lam : ℝ) (α β α' β' : ℂ)
    (hU : ∀ x, U ((L0 + Lb0) (U.symm x))
      = (lam : ℂ) • (L0 + Lb0) x + α • L1 x + β • Lm1 x + α' • Lb1 x + β' • Lbm1 x)
    (ψ : V) (hψ : L0 ψ = Lb0 ψ) :
    ⟪U.symm ψ, (L0 + Lb0) (U.symm ψ)⟫_ℂ / (‖U.symm ψ‖ : ℂ) ^ 2
      = lam * (⟪ψ, (L0 + Lb0) ψ⟫_ℂ / (‖ψ‖ : ℂ) ^ 2) := by
  rw [mobius_expectation L0 L1 Lm1 Lb0 Lb1 Lbm1 hL0 hLb0 h1 hm1 hb1 hbm1 c1 cm1 cb1 cbm1 U lam
    α β α' β' hU ψ hψ, U.symm.norm_map, mul_div_assoc]

/-- **Eq. (S2) with the explicit factor `λ = (1 + |z₀|²)/(1 - |z₀|²)`.**

`ρ` and `ρb` are commuting representations, on the invariant domain `V`, of the Lie algebra of
`2 × 2` matrices (holomorphic and antiholomorphic Möbius generators; `L₀ = ρ diag(1/2,-1/2)`,
and the proof applies `mobius_expectation` with `L₋₁ = ρ E₁₂`, `L₁ = ρ E₂₁`, and likewise for
`ρb`), with `L₀` and `L̄₀` symmetric.  (The Virasoro-normalised lowering operator, the one with
`[L₁, L₋₁] = 2 L₀`, is `-ρ E₂₁`, see `sl2_comm_E21_E12`; only the `ad L₀`-weights
`[L₀, L₁] = -L₁`, `[L₀, L₋₁] = L₋₁` enter `mobius_expectation`, so the sign of `L₁` is
immaterial and no minus sign is used.)  The unitary
`U` implements the disk automorphism `m(z) = (z + z₀)/(1 + z̄₀ z)`: conjugation by `U` acts on
`L₀` through the adjoint action of `g = !![1, z₀; z̄₀, 1]` and on `L̄₀` through that of the
complex-conjugate matrix.  If `ψ` is rotation invariant (`L₀ ψ = L̄₀ ψ`) then, with
`D = L₀ + L̄₀`,  `⟨U⁻¹ψ| D |U⁻¹ψ⟩ = λ ⟨ψ| D |ψ⟩`. -/
theorem mobius_expectation_of_sl2_rep
    (ρ ρb : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (V →ₗ[ℂ] V))
    (hρ : ∀ X Y, ρ (X * Y - Y * X) = ρ X ∘ₗ ρ Y - ρ Y ∘ₗ ρ X)
    (hρb : ∀ X Y, ρb (X * Y - Y * X) = ρb X ∘ₗ ρb Y - ρb Y ∘ₗ ρb X)
    (hcomm : ∀ X Y, ρ X ∘ₗ ρb Y = ρb Y ∘ₗ ρ X)
    (hL0 : (ρ !![1/2, 0; 0, -1/2]).IsSymmetric) (hLb0 : (ρb !![1/2, 0; 0, -1/2]).IsSymmetric)
    {z₀ : ℂ} (hz : ‖z₀‖ < 1) (U : V ≃ₗᵢ[ℂ] V)
    (hU : ∀ x, U (ρ !![1/2, 0; 0, -1/2] (U.symm x))
      = ρ (!![1, z₀; conj z₀, 1] * !![1/2, 0; 0, -1/2] * (!![1, z₀; conj z₀, 1])⁻¹) x)
    (hUb : ∀ x, U (ρb !![1/2, 0; 0, -1/2] (U.symm x))
      = ρb (!![1, conj z₀; z₀, 1] * !![1/2, 0; 0, -1/2] * (!![1, conj z₀; z₀, 1])⁻¹) x)
    (ψ : V) (hψ : ρ !![1/2, 0; 0, -1/2] ψ = ρb !![1/2, 0; 0, -1/2] ψ) :
    ⟪U.symm ψ, (ρ !![1/2, 0; 0, -1/2] + ρb !![1/2, 0; 0, -1/2]) (U.symm ψ)⟫_ℂ
      = mobiusLam z₀ * ⟪ψ, (ρ !![1/2, 0; 0, -1/2] + ρb !![1/2, 0; 0, -1/2]) ψ⟫_ℂ := by
  refine mobius_expectation (ρ !![1/2, 0; 0, -1/2]) (ρ !![0, 0; 1, 0]) (ρ !![0, 1; 0, 0])
    (ρb !![1/2, 0; 0, -1/2]) (ρb !![0, 0; 1, 0]) (ρb !![0, 1; 0, 0]) hL0 hLb0
    ?_ ?_ ?_ ?_ (hcomm _ _) (hcomm _ _) (hcomm _ _).symm (hcomm _ _).symm U (mobiusLam z₀)
    (conj z₀ / (1 - (‖z₀‖ : ℂ) ^ 2)) (-z₀ / (1 - (‖z₀‖ : ℂ) ^ 2))
    (z₀ / (1 - (‖z₀‖ : ℂ) ^ 2)) (-conj z₀ / (1 - (‖z₀‖ : ℂ) ^ 2)) ?_ ψ hψ
  · rw [← hρ, sl2_comm_L0_E21, map_neg]
  · rw [← hρ, sl2_comm_L0_E12]
  · rw [← hρb, sl2_comm_L0_E21, map_neg]
  · rw [← hρb, sl2_comm_L0_E12]
  · intro x
    rw [LinearMap.add_apply, map_add, hU, hUb, adjoint_action_L0 z₀ hz,
      adjoint_action_L0_conj z₀ hz]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
    abel

end Expectation

/-! ## Spectral form: the hypothesis `BoundaryFlow.mobius` -/

section Spectral

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If `Dx` is the image of `x` under the operator that is diagonal in the Hilbert basis `b` with
real eigenvalues `Δ` (i.e. `⟨bᵢ|Dx⟩ = Δᵢ ⟨bᵢ|x⟩` for all `i`), then the energy sum
`∑ᵢ Δᵢ |⟨bᵢ|x⟩|²` converges to `⟨x|Dx⟩` (which is therefore real). -/
theorem hasSum_energy_of_diagonal (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ) {x Dx : H}
    (h : ∀ i, ⟪b i, Dx⟫_ℂ = Δ i * ⟪b i, x⟫_ℂ) :
    HasSum (fun i => ((Δ i * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪x, Dx⟫_ℂ := by
  have h1 := b.hasSum_inner_mul_inner x Dx
  have h2 : (fun i => ⟪x, b i⟫_ℂ * ⟪b i, Dx⟫_ℂ)
      = fun i => ((Δ i * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    funext i
    rw [h i, ← inner_conj_symm x (b i)]
    push_cast
    rw [← Complex.conj_mul' ⟪b i, x⟫_ℂ]
    ring
  rwa [h2] at h1

/-- Real form of `hasSum_energy_of_diagonal`. -/
theorem hasSum_energy_re_of_diagonal (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ) {x Dx : H}
    (h : ∀ i, ⟪b i, Dx⟫_ℂ = Δ i * ⟪b i, x⟫_ℂ) :
    HasSum (fun i => Δ i * ‖⟪b i, x⟫_ℂ‖ ^ 2) (⟪x, Dx⟫_ℂ).re := by
  have h3 := Complex.hasSum_re (hasSum_energy_of_diagonal b Δ h)
  simp only [Complex.ofReal_re] at h3
  exact h3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The diagonality hypothesis `hD` of the theorems below holds as soon as the basis vectors lie
in the domain (`b i = j (e i)`) and are eigenvectors, `D (e i) = Δ i • e i`, of the symmetric
operator `D` on the domain `V` (`j : V → H` is the isometric inclusion). -/
theorem inner_basis_apply_of_eigenbasis (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ)
    (j : V →ₗᵢ[ℂ] H) (D : V →ₗ[ℂ] V) (hDsymm : D.IsSymmetric)
    (e : ι → V) (he : ∀ i, j (e i) = b i) (hDe : ∀ i, D (e i) = (Δ i : ℂ) • e i)
    (x : V) (i : ι) :
    ⟪b i, j (D x)⟫_ℂ = Δ i * ⟪b i, j x⟫_ℂ := by
  rw [← he i, j.inner_map_map, j.inner_map_map, ← hDsymm (e i) x, hDe i, inner_smul_left,
    Complex.conj_ofReal]

/-- From an identity between expectation values on the domain `V` to the spectral sums in the
Hilbert space `H`.  `j : V → H` is the isometric inclusion of the domain, `D` is a linear
operator on `V` that is diagonal in the Hilbert basis `b` with eigenvalues `Δ`, and the unitary
`U` of `H` restricts to the unitary `UV` of `V`. -/
theorem hasSum_energy_symm_of_expectation (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ)
    (j : V →ₗᵢ[ℂ] H) (D : V →ₗ[ℂ] V)
    (hD : ∀ x i, ⟪b i, j (D x)⟫_ℂ = Δ i * ⟪b i, j x⟫_ℂ)
    (U : H ≃ₗᵢ[ℂ] H) (UV : V ≃ₗᵢ[ℂ] V) (hUV : ∀ x, j (UV x) = U (j x))
    (lam : ℝ) (ψ : V)
    (hexp : ⟪UV.symm ψ, D (UV.symm ψ)⟫_ℂ = lam * ⟪ψ, D ψ⟫_ℂ) :
    HasSum (fun i => Δ i * ‖⟪b i, U.symm (j ψ)⟫_ℂ‖ ^ 2)
      (lam * ∑' i, Δ i * ‖⟪b i, j ψ⟫_ℂ‖ ^ 2) := by
  have hsymm : U.symm (j ψ) = j (UV.symm ψ) := by
    rw [LinearIsometryEquiv.symm_apply_eq, ← hUV, LinearIsometryEquiv.apply_symm_apply]
  have h1 := hasSum_energy_re_of_diagonal b Δ (hD (UV.symm ψ))
  have h2 := hasSum_energy_re_of_diagonal b Δ (hD ψ)
  rw [j.inner_map_map, hexp, Complex.re_ofReal_mul, ← j.inner_map_map, ← h2.tsum_eq] at h1
  rw [hsymm]
  exact h1

/-- **Eq. (S2) in spectral form** — exactly the shape of the hypothesis `BoundaryFlow.mobius` of
`ImpurityBound/Core/Setup.lean`.

`H` is the bulk Hilbert space with a Hilbert basis `b` of eigenvectors of `D` (eigenvalues `Δ`),
`j : V → H` the isometric inclusion of an invariant domain on which `L₀, L_{±1}, L̄₀, L̄_{±1}`
act, with `D = L₀ + L̄₀` diagonal in `b`; the unitary `U` of `H` maps the domain to itself
(`UV` is its restriction) and satisfies `U D U⁻¹ = λ D + α L₁ + β L₋₁ + α' L̄₁ + β' L̄₋₁` there.
For a rotation-invariant vector `ψ` of the domain,
`∑ᵢ Δᵢ |⟨bᵢ|U⁻¹ψ⟩|² = λ ∑ᵢ Δᵢ |⟨bᵢ|ψ⟩|²`, the left-hand side being summable. -/
theorem mobius_energy_hasSum (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ) (j : V →ₗᵢ[ℂ] H)
    (L0 L1 Lm1 Lb0 Lb1 Lbm1 : V →ₗ[ℂ] V)
    (hD : ∀ x i, ⟪b i, j ((L0 + Lb0) x)⟫_ℂ = Δ i * ⟪b i, j x⟫_ℂ)
    (hL0 : L0.IsSymmetric) (hLb0 : Lb0.IsSymmetric)
    (h1 : L0 ∘ₗ L1 - L1 ∘ₗ L0 = -L1) (hm1 : L0 ∘ₗ Lm1 - Lm1 ∘ₗ L0 = Lm1)
    (hb1 : Lb0 ∘ₗ Lb1 - Lb1 ∘ₗ Lb0 = -Lb1) (hbm1 : Lb0 ∘ₗ Lbm1 - Lbm1 ∘ₗ Lb0 = Lbm1)
    (c1 : L0 ∘ₗ Lb1 = Lb1 ∘ₗ L0) (cm1 : L0 ∘ₗ Lbm1 = Lbm1 ∘ₗ L0)
    (cb1 : Lb0 ∘ₗ L1 = L1 ∘ₗ Lb0) (cbm1 : Lb0 ∘ₗ Lm1 = Lm1 ∘ₗ Lb0)
    (U : H ≃ₗᵢ[ℂ] H) (UV : V ≃ₗᵢ[ℂ] V) (hUV : ∀ x, j (UV x) = U (j x))
    (lam : ℝ) (α β α' β' : ℂ)
    (hU : ∀ x, UV ((L0 + Lb0) (UV.symm x))
      = (lam : ℂ) • (L0 + Lb0) x + α • L1 x + β • Lm1 x + α' • Lb1 x + β' • Lbm1 x)
    (ψ : V) (hψ : L0 ψ = Lb0 ψ) :
    HasSum (fun i => Δ i * ‖⟪b i, U.symm (j ψ)⟫_ℂ‖ ^ 2)
      (lam * ∑' i, Δ i * ‖⟪b i, j ψ⟫_ℂ‖ ^ 2) :=
  hasSum_energy_symm_of_expectation b Δ j (L0 + Lb0) hD U UV hUV lam ψ
    (mobius_expectation L0 L1 Lm1 Lb0 Lb1 Lbm1 hL0 hLb0 h1 hm1 hb1 hbm1 c1 cm1 cb1 cbm1 UV lam
      α β α' β' hU ψ hψ)

/-- **Eq. (S2) in spectral form with the explicit `λ = (1 + |z₀|²)/(1 - |z₀|²)`**: the
combination of `mobius_expectation_of_sl2_rep` with `hasSum_energy_symm_of_expectation`.
With `lamStar = mobiusLam z₀` this is the hypothesis `BoundaryFlow.mobius`. -/
theorem mobius_energy_hasSum_of_sl2_rep (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ) (j : V →ₗᵢ[ℂ] H)
    (ρ ρb : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (V →ₗ[ℂ] V))
    (hD : ∀ x i, ⟪b i, j ((ρ !![1/2, 0; 0, -1/2] + ρb !![1/2, 0; 0, -1/2]) x)⟫_ℂ
      = Δ i * ⟪b i, j x⟫_ℂ)
    (hρ : ∀ X Y, ρ (X * Y - Y * X) = ρ X ∘ₗ ρ Y - ρ Y ∘ₗ ρ X)
    (hρb : ∀ X Y, ρb (X * Y - Y * X) = ρb X ∘ₗ ρb Y - ρb Y ∘ₗ ρb X)
    (hcomm : ∀ X Y, ρ X ∘ₗ ρb Y = ρb Y ∘ₗ ρ X)
    (hL0 : (ρ !![1/2, 0; 0, -1/2]).IsSymmetric) (hLb0 : (ρb !![1/2, 0; 0, -1/2]).IsSymmetric)
    {z₀ : ℂ} (hz : ‖z₀‖ < 1)
    (U : H ≃ₗᵢ[ℂ] H) (UV : V ≃ₗᵢ[ℂ] V) (hUV : ∀ x, j (UV x) = U (j x))
    (hU : ∀ x, UV (ρ !![1/2, 0; 0, -1/2] (UV.symm x))
      = ρ (!![1, z₀; conj z₀, 1] * !![1/2, 0; 0, -1/2] * (!![1, z₀; conj z₀, 1])⁻¹) x)
    (hUb : ∀ x, UV (ρb !![1/2, 0; 0, -1/2] (UV.symm x))
      = ρb (!![1, conj z₀; z₀, 1] * !![1/2, 0; 0, -1/2] * (!![1, conj z₀; z₀, 1])⁻¹) x)
    (ψ : V) (hψ : ρ !![1/2, 0; 0, -1/2] ψ = ρb !![1/2, 0; 0, -1/2] ψ) :
    HasSum (fun i => Δ i * ‖⟪b i, U.symm (j ψ)⟫_ℂ‖ ^ 2)
      (mobiusLam z₀ * ∑' i, Δ i * ‖⟪b i, j ψ⟫_ℂ‖ ^ 2) :=
  hasSum_energy_symm_of_expectation b Δ j _ hD U UV hUV (mobiusLam z₀) ψ
    (mobius_expectation_of_sl2_rep ρ ρb hρ hρb hcomm hL0 hLb0 hz UV hU hUb ψ hψ)

end Spectral

end ImpurityBound

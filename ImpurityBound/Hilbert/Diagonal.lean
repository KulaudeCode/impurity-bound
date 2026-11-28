import Mathlib

/-!
# Diagonal operators in a Hilbert basis and the semigroup `e^{-sD}`

This file provides the operator-theoretic vocabulary for the *bulk dilatation operator*
`D = L₀ + L̄₀` of the paper "Bulk Entanglement Bounds Quantum Impurity Entropy from Below".
The paper never uses `D` itself (an unbounded operator) but only the bounded operators
`e^{-sD}` (`s ≥ 0`), written `r^D` with `r = e^{-s} ∈ (0, 1]`:

* Eq. (6): `Z(L, β) = e^{πcL/(6β)} ‖e^{-πLD/β} |B_β⟩‖²` and the sentence "propagation across half
  the strip prepares the state `e^{-πuD}|B_β⟩`";
* the paragraph before Eq. (16): "its transfer operator is `P(|0⟩, v) = U r^D v`", and
  Eq. (16) itself, `‖r^D U† ψ_u‖² ≥ r^{2⟨D⟩}` ("the spectral measure of `D`");
* the paragraph before Eq. (19): "increasing the aspect ratio from one to `u ≥ 1` suppresses the
  relative contribution of a state of dimension `Δ` by `e^{-2π(u-1)Δ}`";
* Sec. S4: "shrinking each circular cap from `s` to `s_*` acts on that leg by `(s_*/s)^D`, a
  contraction that preserves the vacuum", the transfer operator `e^{-πD/3} U e^{-ℓD}` and
  "`e^{-πD/3}|ψ_{2/3}⟩ = [a₀(2/3)/a₀(1)] |ψ₁⟩`" (the semigroup law).

We model `D` by a Hilbert basis `b : HilbertBasis ι ℂ H` of eigenvectors together with the
eigenvalues (scaling dimensions) `Δ : ι → ℝ`, and define `e^{-sD}` as the bounded operator that
is diagonal in `b` with eigenvalues `e^{-sΔᵢ}`.

## Main definitions

* `ImpurityBound.diagOp b f` : the bounded operator diagonal in the Hilbert basis `b` with
  eigenvalues `f : ι → ℂ`.  It is the honest diagonal operator when `f` is bounded and the junk
  value `0` otherwise (`diagOp_of_not_bounded`); all structural lemmas assume boundedness.
* `ImpurityBound.expNegD b Δ s` : `e^{-sD} = diagOp b (fun i => e^{-sΔᵢ})`.

## Main statements

* `inner_basis_diagOp`, `diagOp_basis`, `diagOp_unique` : characterisations of `diagOp`.
* `diagOp_comp`, `diagOp_one`, `adjoint_diagOp`, `norm_diagOp_apply_le` : algebra and norm.
* `hasSum_norm_sq_inner` (Parseval), `hasSum_norm_sq_diagOp`, `hasSum_inner_diagOp`.
* `inner_basis_expNegD`, `expNegD_zero`, `expNegD_add` (semigroup), `adjoint_expNegD`,
  `inner_expNegD_left` (self-adjointness), `norm_expNegD_apply_le` (contraction),
  `expNegD_apply_eigen` (the vacuum is preserved), `hasSum_norm_sq_expNegD`
  (`‖e^{-sD}x‖² = ∑ᵢ e^{-2sΔᵢ} |⟨bᵢ|x⟩|²`, the spectral-measure formula used with Jensen's
  inequality in Eq. (16) and for the closed-channel sum in Eq. (6)).
* `norm_expNegD_apply_le_of_gap` : on vectors without components below `Δ₁`,
  `‖e^{-sD}x‖ ≤ e^{-sΔ₁}‖x‖` (the suppression factor quoted before Eq. (19)).

## Implementation notes

* The lemmas about `expNegD` assume `0 ≤ Δ i` for all `i` (unitarity: scaling dimensions are
  nonnegative) and `0 ≤ s`; this makes the eigenvalues `e^{-sΔᵢ}` bounded by `1`, so that
  `expNegD` is the honest operator and not the junk value.  `expNegD_zero` needs no hypothesis.
* An inner product space with a `HilbertBasis` is automatically complete, so `[CompleteSpace H]`
  is only assumed where Mathlib's `ContinuousLinearMap.adjoint` requires the instance.
* Inner products follow Mathlib's convention: `⟪x, y⟫_ℂ` is conjugate-linear in `x`.
-/

open scoped InnerProductSpace ENNReal

namespace ImpurityBound

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Coefficients in a Hilbert basis -/

/-- Two vectors with the same coefficients in a Hilbert basis are equal. -/
theorem ext_inner_basis (b : HilbertBasis ι ℂ H) {x y : H}
    (h : ∀ i, ⟪b i, x⟫_ℂ = ⟪b i, y⟫_ℂ) : x = y := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply, b.repr_apply_apply, h i]

/-- **Parseval's identity** in a Hilbert basis: `∑ᵢ |⟨bᵢ|x⟩|² = ‖x‖²`. -/
theorem hasSum_norm_sq_inner (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by simp) (b.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using h

/-- Parseval's identity as an equation between a norm and a `tsum`. -/
theorem norm_sq_eq_tsum_inner (b : HilbertBasis ι ℂ H) (x : H) :
    ‖x‖ ^ 2 = ∑' i, ‖⟪b i, x⟫_ℂ‖ ^ 2 :=
  (hasSum_norm_sq_inner b x).tsum_eq.symm

/-! ### Diagonal operators -/

/-- Multiplying the coefficient sequence of `x` by a bounded sequence gives an `ℓ²` sequence. -/
theorem memℓp_mul_repr (b : HilbertBasis ι ℂ H) {f : ι → ℂ} {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C)
    (x : H) : Memℓp (fun i => f i * b.repr x i) 2 := by
  refine ((lp.memℓp (b.repr x)).const_mul (C : ℂ)).mono' fun i => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hf i).trans (le_abs_self C)) (norm_nonneg _)

/-- The linear map underlying `diagOp` for a bounded eigenvalue sequence: it multiplies the
`i`-th coefficient in the basis `b` by `f i`.  (Auxiliary; use `diagOp`.) -/
noncomputable def diagLin (b : HilbertBasis ι ℂ H) (f : ι → ℂ)
    (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) : H →ₗ[ℂ] H where
  toFun x := b.repr.symm ⟨fun i => f i * b.repr x i, memℓp_mul_repr b hf.choose_spec x⟩
  map_add' x y := by
    apply b.repr.injective
    apply lp.ext
    funext i
    simp only [LinearIsometryEquiv.apply_symm_apply, map_add, lp.coeFn_add, Pi.add_apply,
      mul_add]
  map_smul' c x := by
    apply b.repr.injective
    apply lp.ext
    funext i
    simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, mul_left_comm]

/-- Coefficients of `diagLin b f hf x`. -/
theorem repr_diagLin (b : HilbertBasis ι ℂ H) {f : ι → ℂ} (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C)
    (x : H) (i : ι) : b.repr (diagLin b f hf x) i = f i * b.repr x i := by
  simp [diagLin]

/-- `diagLin` is bounded by any bound on the eigenvalues. -/
theorem norm_diagLin_le (b : HilbertBasis ι ℂ H) {f : ι → ℂ} (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C)
    {C : ℝ} (hC : ∀ i, ‖f i‖ ≤ C) (x : H) : ‖diagLin b f hf x‖ ≤ |C| * ‖x‖ := by
  have h1 : ‖b.repr (diagLin b f hf x)‖ ≤ ‖(C : ℂ) • b.repr x‖ := by
    refine lp.norm_mono (by norm_num) fun i => ?_
    rw [repr_diagLin, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hC i).trans (le_abs_self C)) (norm_nonneg _)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
  simpa using h1

open Classical in
/-- The bounded operator that is diagonal in the Hilbert basis `b` with eigenvalues `f`
(junk value `0` if `f` is unbounded). -/
noncomputable def diagOp (b : HilbertBasis ι ℂ H) (f : ι → ℂ) : H →L[ℂ] H :=
  if hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C then
    (diagLin b f hf).mkContinuousOfExistsBound
      ⟨|hf.choose|, norm_diagLin_le b hf hf.choose_spec⟩
  else 0

/-- For bounded `f`, `diagOp` is the coefficientwise multiplication `diagLin`. -/
theorem diagOp_apply_of_bounded (b : HilbertBasis ι ℂ H) {f : ι → ℂ}
    (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) (x : H) : diagOp b f x = diagLin b f hf x := by
  rw [diagOp, dite_eq_left hf]
  rfl

/-- The junk value: `diagOp b f = 0` when the eigenvalue sequence `f` is unbounded. -/
theorem diagOp_of_not_bounded (b : HilbertBasis ι ℂ H) {f : ι → ℂ}
    (hf : ¬ ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) : diagOp b f = 0 := by
  rw [diagOp, dite_eq_right hf]

/-- The defining property of `diagOp`: it multiplies the `i`-th coefficient by `f i`,
`⟨bᵢ| diagOp b f |x⟩ = fᵢ ⟨bᵢ|x⟩`. -/
theorem inner_basis_diagOp (b : HilbertBasis ι ℂ H) {f : ι → ℂ} (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C)
    (i : ι) (x : H) : ⟪b i, diagOp b f x⟫_ℂ = f i * ⟪b i, x⟫_ℂ := by
  rw [diagOp_apply_of_bounded b hf, ← b.repr_apply_apply, ← b.repr_apply_apply, repr_diagLin]

/-- The basis vectors are eigenvectors: `diagOp b f (b i) = f i • b i`. -/
theorem diagOp_basis (b : HilbertBasis ι ℂ H) {f : ι → ℂ} (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C)
    (i : ι) : diagOp b f (b i) = f i • b i := by
  classical
  refine ext_inner_basis b fun j => ?_
  rw [inner_basis_diagOp b hf, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j i]
  split_ifs with h
  · rw [h]
  · simp

/-- Uniqueness: a bounded operator with `T (b i) = f i • b i` for all `i` is `diagOp b f`. -/
theorem diagOp_unique (b : HilbertBasis ι ℂ H) {f : ι → ℂ} (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C)
    (T : H →L[ℂ] H) (hT : ∀ i, T (b i) = f i • b i) : T = diagOp b f := by
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span) ?_
  rintro _ ⟨i, rfl⟩
  rw [hT, diagOp_basis b hf]

/-- Diagonal operators compose by multiplying eigenvalues. -/
theorem diagOp_comp (b : HilbertBasis ι ℂ H) {f g : ι → ℂ} (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C)
    (hg : ∃ C : ℝ, ∀ i, ‖g i‖ ≤ C) :
    (diagOp b f).comp (diagOp b g) = diagOp b (fun i => f i * g i) := by
  have hfg : ∃ C : ℝ, ∀ i, ‖f i * g i‖ ≤ C := by
    obtain ⟨Cf, hCf⟩ := hf
    obtain ⟨Cg, hCg⟩ := hg
    refine ⟨Cf * Cg, fun i => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hCf i) (hCg i) (norm_nonneg _) ((norm_nonneg _).trans (hCf i))
  ext x
  refine ext_inner_basis b fun i => ?_
  rw [ContinuousLinearMap.comp_apply, inner_basis_diagOp b hf, inner_basis_diagOp b hg,
    inner_basis_diagOp b hfg, mul_assoc]

/-- Diagonal operators commute. -/
theorem diagOp_comm (b : HilbertBasis ι ℂ H) {f g : ι → ℂ} (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C)
    (hg : ∃ C : ℝ, ∀ i, ‖g i‖ ≤ C) :
    (diagOp b f).comp (diagOp b g) = (diagOp b g).comp (diagOp b f) := by
  rw [diagOp_comp b hf hg, diagOp_comp b hg hf]
  simp only [mul_comm]

/-- The diagonal operator with all eigenvalues `1` is the identity. -/
theorem diagOp_one (b : HilbertBasis ι ℂ H) :
    diagOp b (fun _ => (1 : ℂ)) = ContinuousLinearMap.id ℂ H := by
  have h1 : ∃ C : ℝ, ∀ _ : ι, ‖(1 : ℂ)‖ ≤ C := ⟨1, fun _ => by simp⟩
  ext x
  refine ext_inner_basis b fun i => ?_
  rw [inner_basis_diagOp b h1, one_mul, ContinuousLinearMap.id_apply]

/-- A diagonal operator with eigenvalues bounded by `C` satisfies `‖diagOp b f x‖ ≤ C ‖x‖`. -/
theorem norm_diagOp_apply_le (b : HilbertBasis ι ℂ H) {f : ι → ℂ} {C : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ C) (x : H) : ‖diagOp b f x‖ ≤ C * ‖x‖ := by
  rw [diagOp_apply_of_bounded b ⟨C, hf⟩]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have hx : x = 0 := ext_inner_basis b fun i => isEmptyElim i
    simp [hx]
  · have hC : 0 ≤ C := (norm_nonneg _).trans (hf i)
    simpa [abs_of_nonneg hC] using norm_diagLin_le b ⟨C, hf⟩ hf x

/-- Operator-norm version of `norm_diagOp_apply_le`. -/
theorem norm_diagOp_le (b : HilbertBasis ι ℂ H) {f : ι → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, ‖f i‖ ≤ C) : ‖diagOp b f‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (norm_diagOp_apply_le b hf)

/-- Parseval for the image of a diagonal operator:
`‖diagOp b f x‖² = ∑ᵢ |fᵢ|² |⟨bᵢ|x⟩|²`. -/
theorem hasSum_norm_sq_diagOp (b : HilbertBasis ι ℂ H) {f : ι → ℂ}
    (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) (x : H) :
    HasSum (fun i => ‖f i‖ ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖diagOp b f x‖ ^ 2) := by
  simpa only [inner_basis_diagOp b hf, norm_mul, mul_pow] using
    hasSum_norm_sq_inner b (diagOp b f x)

/-- Matrix elements of a diagonal operator:
`⟨x| diagOp b f |y⟩ = ∑ᵢ fᵢ ⟨x|bᵢ⟩⟨bᵢ|y⟩`. -/
theorem hasSum_inner_diagOp (b : HilbertBasis ι ℂ H) {f : ι → ℂ}
    (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) (x y : H) :
    HasSum (fun i => f i * (⟪x, b i⟫_ℂ * ⟪b i, y⟫_ℂ)) ⟪x, diagOp b f y⟫_ℂ := by
  have h := b.hasSum_inner_mul_inner x (diagOp b f y)
  simp only [inner_basis_diagOp b hf] at h
  convert h using 2 with i
  ring

section Adjoint

variable [CompleteSpace H]

/-- The adjoint of a diagonal operator is diagonal with the conjugate eigenvalues. -/
theorem adjoint_diagOp (b : HilbertBasis ι ℂ H) {f : ι → ℂ} (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) :
    ContinuousLinearMap.adjoint (diagOp b f) = diagOp b (fun i => (starRingEnd ℂ) (f i)) := by
  have hf' : ∃ C : ℝ, ∀ i, ‖(starRingEnd ℂ) (f i)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, fun i => by rw [RCLike.norm_conj]; exact hC i⟩
  ext x
  refine ext_inner_basis b fun i => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, diagOp_basis b hf, inner_smul_left,
    inner_basis_diagOp b hf']

/-- Moving a diagonal operator to the other side of the inner product conjugates the
eigenvalues. -/
theorem inner_diagOp_left (b : HilbertBasis ι ℂ H) {f : ι → ℂ} (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C)
    (x y : H) :
    ⟪diagOp b f x, y⟫_ℂ = ⟪x, diagOp b (fun i => (starRingEnd ℂ) (f i)) y⟫_ℂ := by
  rw [← adjoint_diagOp b hf, ContinuousLinearMap.adjoint_inner_right]

end Adjoint

/-! ### The semigroup `e^{-sD}` -/

/-- `e^{-sD}` where `D` is diagonal with eigenvalues `Δ` in the basis `b`. -/
noncomputable def expNegD (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ) (s : ℝ) : H →L[ℂ] H :=
  diagOp b (fun i => ((Real.exp (-(s * Δ i)) : ℝ) : ℂ))

/-- For `Δ ≥ 0` and `s ≥ 0` the eigenvalues `e^{-sΔᵢ}` of `e^{-sD}` have modulus at most `1`. -/
theorem norm_exp_neg_le_one {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    ‖((Real.exp (-(s * Δ i)) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hs (hΔ i))

/-- For `Δ ≥ 0` and `s ≥ 0` the eigenvalue sequence of `e^{-sD}` is bounded, so `expNegD` is the
honest diagonal operator. -/
theorem exists_bound_exp_neg {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, ∀ i, ‖((Real.exp (-(s * Δ i)) : ℝ) : ℂ)‖ ≤ C :=
  ⟨1, norm_exp_neg_le_one hΔ hs⟩

/-- `⟨bᵢ| e^{-sD} |x⟩ = e^{-sΔᵢ} ⟨bᵢ|x⟩`. -/
theorem inner_basis_expNegD (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ}
    (hs : 0 ≤ s) (i : ι) (x : H) :
    ⟪b i, expNegD b Δ s x⟫_ℂ = (Real.exp (-(s * Δ i)) : ℂ) * ⟪b i, x⟫_ℂ :=
  inner_basis_diagOp b (exists_bound_exp_neg hΔ hs) i x

/-- The basis vectors are eigenvectors of `e^{-sD}`: `e^{-sD} bᵢ = e^{-sΔᵢ} bᵢ`. -/
theorem expNegD_basis (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ}
    (hs : 0 ≤ s) (i : ι) :
    expNegD b Δ s (b i) = (Real.exp (-(s * Δ i)) : ℂ) • b i :=
  diagOp_basis b (exists_bound_exp_neg hΔ hs) i

/-- `e^{-0·D} = 1` (no hypothesis on `Δ` is needed). -/
theorem expNegD_zero (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ) :
    expNegD b Δ 0 = ContinuousLinearMap.id ℂ H := by
  simp [expNegD, diagOp_one]

/-- The semigroup law `e^{-sD} e^{-tD} = e^{-(s+t)D}`. -/
theorem expNegD_add (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expNegD b Δ s).comp (expNegD b Δ t) = expNegD b Δ (s + t) := by
  simp only [expNegD]
  rw [diagOp_comp b (exists_bound_exp_neg hΔ hs) (exists_bound_exp_neg hΔ ht)]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

/-- Pointwise form of the semigroup law. -/
theorem expNegD_expNegD (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) :
    expNegD b Δ s (expNegD b Δ t x) = expNegD b Δ (s + t) x := by
  rw [← expNegD_add b hΔ hs ht, ContinuousLinearMap.comp_apply]

/-- `e^{-sD}` is a contraction: `‖e^{-sD} x‖ ≤ ‖x‖`. -/
theorem norm_expNegD_apply_le (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ}
    (hs : 0 ≤ s) (x : H) : ‖expNegD b Δ s x‖ ≤ ‖x‖ := by
  simpa [expNegD] using norm_diagOp_apply_le b (norm_exp_neg_le_one hΔ hs) x

/-- Operator-norm version of `norm_expNegD_apply_le`. -/
theorem norm_expNegD_le (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ}
    (hs : 0 ≤ s) : ‖expNegD b Δ s‖ ≤ 1 :=
  norm_diagOp_le b zero_le_one (norm_exp_neg_le_one hΔ hs)

/-- `e^{-sD}` fixes every eigenvector of eigenvalue `0` (it "preserves the vacuum"). -/
theorem expNegD_apply_eigen (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ}
    (hs : 0 ≤ s) {i : ι} (hi : Δ i = 0) : expNegD b Δ s (b i) = b i := by
  rw [expNegD_basis b hΔ hs, hi]
  simp

/-- The component of `e^{-sD} x` along an eigenvector of eigenvalue `0` is that of `x`
(the vacuum amplitude is not changed by propagation). -/
theorem inner_eigen_expNegD (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ}
    (hs : 0 ≤ s) {i : ι} (hi : Δ i = 0) (x : H) :
    ⟪b i, expNegD b Δ s x⟫_ℂ = ⟪b i, x⟫_ℂ := by
  rw [inner_basis_expNegD b hΔ hs, hi]
  simp

/-- The spectral weights of `e^{-sD} x`: `|⟨bᵢ| e^{-sD} |x⟩|² = e^{-2sΔᵢ} |⟨bᵢ|x⟩|²`. -/
theorem norm_sq_inner_basis_expNegD (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i)
    {s : ℝ} (hs : 0 ≤ s) (i : ι) (x : H) :
    ‖⟪b i, expNegD b Δ s x⟫_ℂ‖ ^ 2 = Real.exp (-(2 * s * Δ i)) * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  rw [inner_basis_expNegD b hΔ hs, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, sq (Real.exp _), ← Real.exp_add]
  congr 2
  ring

/-- `‖e^{-sD} x‖² = ∑ᵢ e^{-2sΔᵢ} |⟨bᵢ|x⟩|²`: the norm of the propagated state as an integral
of `e^{-2sΔ}` against the spectral measure of `D` in the state `x` (used in Eqs. (6), (16)). -/
theorem hasSum_norm_sq_expNegD (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ}
    (hs : 0 ≤ s) (x : H) :
    HasSum (fun i => Real.exp (-(2 * s * Δ i)) * ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖expNegD b Δ s x‖ ^ 2) := by
  simpa only [norm_sq_inner_basis_expNegD b hΔ hs] using
    hasSum_norm_sq_inner b (expNegD b Δ s x)

/-- `tsum` form of `hasSum_norm_sq_expNegD`: `‖e^{-sD} x‖² = ∑ᵢ e^{-2sΔᵢ} |⟨bᵢ|x⟩|²`. -/
theorem norm_sq_expNegD_eq_tsum (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i)
    {s : ℝ} (hs : 0 ≤ s) (x : H) :
    ‖expNegD b Δ s x‖ ^ 2 = ∑' i, Real.exp (-(2 * s * Δ i)) * ‖⟪b i, x⟫_ℂ‖ ^ 2 :=
  (hasSum_norm_sq_expNegD b hΔ hs x).tsum_eq.symm

/-- Matrix elements of `e^{-sD}`: `⟨x| e^{-sD} |y⟩ = ∑ᵢ e^{-sΔᵢ} ⟨x|bᵢ⟩⟨bᵢ|y⟩`. -/
theorem hasSum_inner_expNegD (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ}
    (hs : 0 ≤ s) (x y : H) :
    HasSum (fun i => (Real.exp (-(s * Δ i)) : ℂ) * (⟪x, b i⟫_ℂ * ⟪b i, y⟫_ℂ))
      ⟪x, expNegD b Δ s y⟫_ℂ :=
  hasSum_inner_diagOp b (exists_bound_exp_neg hΔ hs) x y

/-- Spectral gap: if `x` has no components along eigenvectors with `Δᵢ < Δ₁`, then
`‖e^{-sD} x‖ ≤ e^{-sΔ₁} ‖x‖`.  (Paragraph before Eq. (19): propagation over an extra distance
`s = π(u-1)` suppresses the squared norm of a state of dimension `Δ` by `e^{-2π(u-1)Δ}`.) -/
theorem norm_expNegD_apply_le_of_gap (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i)
    {s : ℝ} (hs : 0 ≤ s) {Δ₁ : ℝ} {x : H} (hx : ∀ i, Δ i < Δ₁ → ⟪b i, x⟫_ℂ = 0) :
    ‖expNegD b Δ s x‖ ≤ Real.exp (-(s * Δ₁)) * ‖x‖ := by
  have h1 := hasSum_norm_sq_expNegD b hΔ hs x
  have h2 := (hasSum_norm_sq_inner b x).mul_left (Real.exp (-(2 * s * Δ₁)))
  have h3 : ‖expNegD b Δ s x‖ ^ 2 ≤ Real.exp (-(2 * s * Δ₁)) * ‖x‖ ^ 2 := by
    refine hasSum_le (fun i => ?_) h1 h2
    by_cases hi : Δ i < Δ₁
    · simp [hx i hi]
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
      have : s * Δ₁ ≤ s * Δ i := mul_le_mul_of_nonneg_left (not_lt.mp hi) hs
      linarith
  have h4 : Real.exp (-(2 * s * Δ₁)) * ‖x‖ ^ 2 = (Real.exp (-(s * Δ₁)) * ‖x‖) ^ 2 := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  rw [h4] at h3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

section Adjoint

variable [CompleteSpace H]

/-- `e^{-sD}` is self-adjoint. -/
theorem adjoint_expNegD (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ}
    (hs : 0 ≤ s) : ContinuousLinearMap.adjoint (expNegD b Δ s) = expNegD b Δ s := by
  simp only [expNegD]
  rw [adjoint_diagOp b (exists_bound_exp_neg hΔ hs)]
  simp only [Complex.conj_ofReal]

/-- `e^{-sD}` is self-adjoint: `⟨e^{-sD} x|y⟩ = ⟨x|e^{-sD} y⟩`. -/
theorem inner_expNegD_left (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {s : ℝ}
    (hs : 0 ≤ s) (x y : H) : ⟪expNegD b Δ s x, y⟫_ℂ = ⟪x, expNegD b Δ s y⟫_ℂ := by
  conv_rhs => rw [← adjoint_expNegD b hΔ hs]
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- `⟨e^{-sD} x|e^{-tD} y⟩ = ⟨x|e^{-(s+t)D} y⟩`. -/
theorem inner_expNegD_expNegD (b : HilbertBasis ι ℂ H) {Δ : ι → ℝ} (hΔ : ∀ i, 0 ≤ Δ i)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : H) :
    ⟪expNegD b Δ s x, expNegD b Δ t y⟫_ℂ = ⟪x, expNegD b Δ (s + t) y⟫_ℂ := by
  rw [inner_expNegD_left b hΔ hs, expNegD_expNegD b hΔ hs ht]

end Adjoint

end ImpurityBound

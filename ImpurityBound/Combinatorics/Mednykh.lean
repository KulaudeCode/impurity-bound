import Mathlib

/-!
# The Frobenius–Mednykh character formula for covers (Sec. S6)

Section S6 of the paper ("Entropy loss and Rényi mutual information in the symmetric orbifold")
quotes, as Ref. [21], the character formula for covers

`# Hom(π₁(Σ_g), S_N) / (N!)^g = (N!)^{g-1} ∑_R (dim R)^{2-2g}`,

"where `R` ranges over the irreducible representations of `S_N`.  There are `p(N)` such
representations, each of dimension at least one.  The torus gives `p(N)`.  At genus two the
trivial representation alone contributes `N!`, and the total weight lies between `N!` and
`N! p(N)`."

This file proves the formula for an **arbitrary finite group** `G` (the Frobenius–Mednykh
formula) on top of Mathlib's Maschke and Wedderburn–Artin theorems, together with the sentences
quoted above.  Nothing is assumed: all statements are unconditional theorems.

## Formulation

* `HomTuples G g` is the set of `g`-tuples of pairs `(aᵢ, bᵢ)` in `G` with
  `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`, i.e. `Hom(π₁(Σ_g), G)` for the standard presentation of the surface group
  (this identification is `Combinatorics.homSurfaceEquiv` of
  `Combinatorics/SurfaceGroupCount.lean`; the present file imports only Mathlib).
* The irreducible representations enter through a Wedderburn decomposition
  `φ : k[G] ≃ₐ[k] Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) k` (`exists_wedderburn`; it exists
  for `k` algebraically closed of characteristic zero, e.g. `k = ℂ`).  The formula is proved for
  *every* such decomposition over every field `k` of characteristic zero.
* The blocks *are* the irreducible representations: block `i` gives a representation
  `blockRepresentation φ i` of `G` on `k^{d i}` which is irreducible
  (`isIrreducible_blockRepresentation`), and every irreducible representation of `G` over `k`
  is equivalent to exactly one of them (`existsUnique_equiv_blockRepresentation`).  So
  `∑ i, (d i)^{2-2g}` is the sum of `(dim R)^{2-2g}` over the irreducible representations `R`
  up to equivalence.

## Main results (`n`, `d`, `φ` a Wedderburn decomposition of `k[G]`)

* `exists_wedderburn`: a decomposition exists (`k` algebraically closed of characteristic `0`).
* `num_blocks_eq_card_conjClasses`: `n = k(G)`, the number of conjugacy classes
  ("there are `p(N)` such representations": for `G = S_N`, `k(G) = p(N)`).
* `sum_sq_dim`: `∑ dᵢ² = |G|`.
* `exists_dim_eq_one` / `exists_trivial_block`: the trivial representation is one of the blocks.
* `mednykh_formula`: for every `g : ℕ`,
  `#HomTuples G g = |G|^{2g-1} ∑ᵢ dᵢ^{2-2g}` (integer powers; an identity in `k`).
  `mednykh_formula_pos` / `mednykh_formula_normalised` are the forms with natural-number powers
  for `g ≥ 1`, the latter in the paper's normalisation `#Hom / |G|^g = |G|^{g-1} ∑ dᵢ^{2-2g}`;
  `mednykh_formula_rat` is the same identity in `ℚ`.
* `frobenius_mednykh`: all of the above bundled over `ℂ`, as an existence statement (the
  blueprint statement); `frobenius_mednykh_irreducible`: the same with the sum running over the
  irreducible complex representations of `G`.
* Special cases used in the paper, as statements about `G` alone:
  `card_homTuples_one` (`g = 1`: `|G| k(G)`),
  `card_homTuples_two_bounds` (`g = 2`: between `|G|³` and `|G|³ k(G)`), and for all `g ≥ 1`
  `card_homTuples_bounds`; `card_commuting_pairs_eq`, `card_genus_two_bounds` restate them on
  the types used in `Combinatorics/SurfaceGroupCount.lean` (with which they agree).
* `symmetric_group_formula`, `symmetric_group_torus`, `symmetric_group_genus_two`: the displayed
  formula of Sec. S6 and the sentences following it, for `G = S_N` (`|G| = N!`).

## Proof

`τ(x) = x(1)` is `|G|⁻¹` times the trace of left multiplication by `x` on `k[G]`
(`trace_mulLeft_monoidAlgebra`); transported to `Π i, M_{dᵢ}(k)` this is
`|G|⁻¹ ∑ᵢ dᵢ tr(xᵢ)` (`card_mul_coeff_one`).  Expanding a matrix unit in the basis of group
elements gives the Schur orthogonality relations for matrix coefficients
(`schur_orthogonality`), whence `K = ∑_{a,b} ⁅a,b⁆` acts on block `i` as the scalar
`(|G|/dᵢ)²` (`map_commSum`).  The number of solutions is the coefficient of `1` in `K^g`
(`coeff_one_commSum_pow`), i.e. `|G|⁻¹ ∑ᵢ dᵢ · dᵢ (|G|/dᵢ)^{2g}`.

`n = k(G)` is obtained from the case `g = 1` of the formula and Mathlib's count of commuting
pairs (`card_comm_eq_card_conjClasses_mul_card`).  The trivial representation is found from
the augmentation `k[G] → k`.  The lower bound `|G|^{2g-1} ≤ #Hom` is its contribution, the
upper bound `#Hom ≤ |G|^{2g-1} k(G)` uses `dᵢ ≥ 1`.

## Conventions and remarks

* The formula is stated with integer powers (`zpow`), `|G|^{2g-1} ∑ dᵢ^{2-2g}`, and then holds
  for all `g : ℕ` including `g = 0` (the sphere: one homomorphism, `|G|⁻¹ ∑ dᵢ² = 1`).
* The identities are stated in the field `k` (or in `ℚ`), the inequalities in `ℕ`.
* `p(N) = k(S_N)` (conjugacy classes of `S_N` ↔ partitions of `N`) is proved in
  `Combinatorics/SurfaceGroupCount.lean`, not here; this file states the `S_N` results with
  `k(S_N) = Fintype.card (ConjClasses (Equiv.Perm (Fin N)))`.
-/

open MonoidAlgebra
open scoped commutatorElement Matrix

universe u

namespace ImpurityBound.Combinatorics.Mednykh

/-! ## The counting problem -/

/-- `HomTuples G g` is the set of `g`-tuples of pairs `(aᵢ, bᵢ)` of elements of `G` with
`⁅a₀, b₀⁆ ⋯ ⁅a_{g-1}, b_{g-1}⁆ = 1`, i.e. `Hom(π₁(Σ_g), G)` for the standard presentation of the
fundamental group of the closed orientable surface of genus `g`. -/
abbrev HomTuples (G : Type*) [Group G] (g : ℕ) : Type _ :=
  {f : Fin g → G × G // (List.ofFn fun i => ⁅(f i).1, (f i).2⁆).prod = 1}

/-- Genus one: `HomTuples G 1` is the set of commuting pairs. -/
def homTuplesOneEquiv (G : Type*) [Group G] : HomTuples G 1 ≃ {p : G × G // Commute p.1 p.2} :=
  (Equiv.funUnique (Fin 1) (G × G)).subtypeEquiv fun f => by
    simp [commutatorElement_eq_one_iff_commute]

/-- Genus two: `HomTuples G 2` is the set of quadruples `(a, b, c, d)` with `⁅a,b⁆ ⁅c,d⁆ = 1`
(the type used in `Combinatorics/SurfaceGroupCount.lean`). -/
def homTuplesTwoEquiv (G : Type*) [Group G] :
    HomTuples G 2 ≃ {q : G × G × G × G // ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1} where
  toFun f := ⟨((f.1 0).1, (f.1 0).2, (f.1 1).1, (f.1 1).2), by simpa using f.2⟩
  invFun q := ⟨![(q.1.1, q.1.2.1), (q.1.2.2.1, q.1.2.2.2)], by simpa using q.2⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- **Genus one** ("the torus gives `p(N)`"): the number of commuting pairs is `k(G) · |G|`.
(This is Mathlib's `card_comm_eq_card_conjClasses_mul_card`, transported to `HomTuples G 1`.) -/
theorem card_homTuples_one (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Fintype.card (HomTuples G 1) = Fintype.card (ConjClasses G) * Fintype.card G := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (homTuplesOneEquiv G),
    card_comm_eq_card_conjClasses_mul_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-! ## Regular traces -/

section traces

variable {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]

/-- An element of the group algebra of a finite group is the sum of its coefficients times the
group elements. -/
theorem eq_sum_coeff_smul_single (x : MonoidAlgebra k G) :
    x = ∑ a, x.coeff a • single a (1 : k) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum_fintype _ _ (fun a => by simp)]
  simp [MonoidAlgebra.smul_single]

/-- The trace of left multiplication by `x` on `k[G]` (the character of the regular
representation) is `|G| · x(1)`. -/
theorem trace_mulLeft_monoidAlgebra (x : MonoidAlgebra k G) :
    LinearMap.trace k (MonoidAlgebra k G) (LinearMap.mulLeft k x)
      = (Fintype.card G : k) * x.coeff 1 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    MonoidAlgebra.basis_apply]
  have : ∀ a : G, ((MonoidAlgebra.basis G k).repr (x * single a 1)) a = x.coeff 1 := by
    intro a
    change (x * single a 1).coeff a = _
    simp
  simp [this]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)]

omit [DecidableEq ι] [∀ i, DecidableEq (m i)] [Fintype ι] [∀ i, Fintype (m i)] in
/-- Coordinates on a product of matrix algebras: the entries. -/
def piMatrixEquivFun : (Π i, Matrix (m i) (m i) k) ≃ₗ[k] ((Σ i, m i × m i) → k) where
  toFun y p := y p.1 p.2.1 p.2.2
  invFun f i := Matrix.of fun j l => f ⟨i, (j, l)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The trace of left multiplication by `y` on `Π i, M_{dᵢ}(k)` is `∑ᵢ dᵢ tr(yᵢ)`. -/
theorem trace_mulLeft_pi_matrix (y : Π i, Matrix (m i) (m i) k) :
    LinearMap.trace k (Π i, Matrix (m i) (m i) k) (LinearMap.mulLeft k y)
      = ∑ i, (Fintype.card (m i) : k) * (y i).trace := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k
    (Module.Basis.ofEquivFun (piMatrixEquivFun (k := k) (m := m)))]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun, LinearMap.mulLeft_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ j l : m i, piMatrixEquivFun (k := k) (m := m)
      (y * piMatrixEquivFun.symm (Pi.single (⟨i, (j, l)⟩ : Σ i, m i × m i) 1)) ⟨i, (j, l)⟩
        = y i j j := by
    intro j l
    change (y i * Matrix.of fun j' l' =>
      (Pi.single (⟨i, (j, l)⟩ : Σ i, m i × m i) (1 : k) : _ → k) ⟨i, (j', l')⟩) j l = _
    rw [Matrix.mul_apply]
    simp [Pi.single_apply]
  simp [this]

variable (φ : MonoidAlgebra k G ≃ₐ[k] Π i, Matrix (m i) (m i) k)

/-- **The regular trace in a Wedderburn decomposition**: `|G| · x(1) = ∑ᵢ dᵢ tr(φ(x)ᵢ)`. -/
theorem card_mul_coeff_one (x : MonoidAlgebra k G) :
    (Fintype.card G : k) * x.coeff 1 = ∑ i, (Fintype.card (m i) : k) * (φ x i).trace := by
  rw [← trace_mulLeft_monoidAlgebra, ← trace_mulLeft_pi_matrix,
    ← LinearMap.trace_conj' (LinearMap.mulLeft k x) φ.toLinearEquiv]
  congr 1
  refine LinearMap.ext fun y => ?_
  simp [LinearEquiv.conj_apply]

end traces

/-! ## The block representations and Schur orthogonality -/

section blockRep

variable {k : Type*} [Field k] {G : Type*} [Group G]
variable {ι : Type*} {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
variable (φ : MonoidAlgebra k G ≃ₐ[k] Π i, Matrix (m i) (m i) k)

/-- The representations `a ↦ (φ(a)ᵢ)ᵢ` of `G` on the blocks of a Wedderburn decomposition. -/
noncomputable def blockRep : G →* Π i, Matrix (m i) (m i) k :=
  (φ : MonoidAlgebra k G →* Π i, Matrix (m i) (m i) k).comp (MonoidAlgebra.of k G)

theorem blockRep_apply (a : G) : blockRep φ a = φ (single a 1) := rfl

end blockRep

section schur

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] [∀ i, Nonempty (m i)]
variable (φ : MonoidAlgebra k G ≃ₐ[k] Π i, Matrix (m i) (m i) k)

/-- **Schur orthogonality** of the matrix coefficients of the block representations:
`∑_a ρᵢ(a)_{rp} ρ_{i'}(a⁻¹)_{qs} = (|G|/dᵢ) δ_{ii'} δ_{rs} δ_{pq}`. -/
theorem schur_orthogonality (i i' : ι) (r p : m i) (q s : m i') :
    ∑ a, blockRep φ a i r p * blockRep φ a⁻¹ i' q s
      = (Fintype.card G : k) / (Fintype.card (m i') : k) *
          (Pi.single i' (Matrix.single s q (1 : k)) : Π i, Matrix (m i) (m i) k) i r p := by
  classical
  set y : Π i, Matrix (m i) (m i) k := Pi.single i' (Matrix.single s q (1 : k)) with hy
  set x := φ.symm y with hx
  have hG : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd : (Fintype.card (m i') : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcoeff : ∀ a : G, (Fintype.card G : k) * x.coeff a
      = (Fintype.card (m i') : k) * blockRep φ a⁻¹ i' q s := by
    intro a
    have h1 : x.coeff a = (x * single a⁻¹ 1).coeff 1 := by simp
    rw [h1, card_mul_coeff_one φ]
    rw [Finset.sum_eq_single i']
    · simp [hx, hy, blockRep_apply, Matrix.trace_single_mul]
    · intro j _ hj
      simp [hx, hy, Pi.single_eq_of_ne hj]
    · simp
  have hy' : y = ∑ a, x.coeff a • blockRep φ a := by
    have : y = φ x := by simp [hx]
    rw [this]
    conv_lhs => rw [eq_sum_coeff_smul_single x]
    simp only [map_sum, map_smul, blockRep_apply]
  rw [hy']
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hcoeff a
  field_simp
  linear_combination -(blockRep φ a i r p) * this

/-- Averaging over the group: `∑_b ρ(b) Y ρ(b)⁻¹` is the scalar `(|G|/dᵢ) tr(Yᵢ)` on block `i`. -/
theorem sum_conj_apply (Y : Π i, Matrix (m i) (m i) k) (i : ι) :
    (∑ b, blockRep φ b * Y * blockRep φ b⁻¹) i
      = ((Fintype.card G : k) / (Fintype.card (m i) : k) * (Y i).trace) •
          (1 : Matrix (m i) (m i) k) := by
  classical
  ext r s
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.mul_apply, Matrix.mul_apply, Finset.sum_mul,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ q p : m i, ∑ b, blockRep φ b i r p * Y i p q * blockRep φ b⁻¹ i q s
      = Y i p q * ((Fintype.card G : k) / (Fintype.card (m i) : k) *
          (if s = r ∧ q = p then 1 else 0)) := by
    intro q p
    have := schur_orthogonality φ i i r p q s
    rw [Pi.single_eq_same, Matrix.single_apply] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∀ q : m i, ∑ b, ∑ p, blockRep φ b i r p * Y i p q * blockRep φ b⁻¹ i q s
      = ∑ p, Y i p q * ((Fintype.card G : k) / (Fintype.card (m i) : k) *
          (if s = r ∧ q = p then 1 else 0)) := by
    intro q
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => h1 q p
  rw [Finset.sum_congr rfl fun q _ => h2 q]
  by_cases hrs : r = s
  · subst hrs
    simp [Matrix.trace, Finset.mul_sum, mul_comm]
  · have : ¬ s = r := fun h => hrs h.symm
    simp [this, hrs]

/-- `∑_a χᵢ(a⁻¹) ρ(a) = (|G|/dᵢ) eᵢ`, with `eᵢ` the central idempotent of block `i`. -/
theorem sum_trace_smul (i₀ : ι) :
    ∑ a, (blockRep φ a⁻¹ i₀).trace • blockRep φ a
      = ((Fintype.card G : k) / (Fintype.card (m i₀) : k)) •
          (Pi.single i₀ 1 : Π i, Matrix (m i) (m i) k) := by
  classical
  ext i r p
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ q : m i₀, ∑ a, blockRep φ a⁻¹ i₀ q q * blockRep φ a i r p
      = (Fintype.card G : k) / (Fintype.card (m i₀) : k) *
          (Pi.single i₀ (Matrix.single q q (1 : k)) : Π i, Matrix (m i) (m i) k) i r p := by
    intro q
    rw [← schur_orthogonality φ i i₀ r p q q]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun q _ => h1 q, ← Finset.mul_sum]
  congr 1
  by_cases h : i = i₀
  · subst h
    simp only [Pi.single_eq_same, Matrix.single_apply, Matrix.one_apply]
    by_cases hrp : r = p
    · subst hrp
      simp
    · rw [ite_eq_right hrp]
      refine Finset.sum_eq_zero fun q _ => ite_eq_right ?_
      rintro ⟨rfl, rfl⟩
      exact hrp rfl
  · simp [Pi.single_eq_of_ne h]

/-- `∑_{a,b} ρ(a) ρ(b) ρ(a)⁻¹ ρ(b)⁻¹` is the scalar `(|G|/dᵢ)²` on block `i`. -/
theorem sum_commutator_apply (i : ι) :
    (∑ a, ∑ b, blockRep φ a * blockRep φ b * blockRep φ a⁻¹ * blockRep φ b⁻¹) i
      = ((Fintype.card G : k) / (Fintype.card (m i) : k)) ^ 2 •
          (1 : Matrix (m i) (m i) k) := by
  classical
  have h1 : ∀ a : G, (∑ b, blockRep φ a * blockRep φ b * blockRep φ a⁻¹ * blockRep φ b⁻¹) i
      = ((Fintype.card G : k) / (Fintype.card (m i) : k)) •
          ((blockRep φ a⁻¹ i).trace • blockRep φ a) i := by
    intro a
    have : ∑ b, blockRep φ a * blockRep φ b * blockRep φ a⁻¹ * blockRep φ b⁻¹
        = blockRep φ a * ∑ b, blockRep φ b * blockRep φ a⁻¹ * blockRep φ b⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by simp only [mul_assoc]
    rw [this, Pi.mul_apply, sum_conj_apply]
    simp [smul_smul]
  rw [Finset.sum_apply, Finset.sum_congr rfl fun a _ => h1 a, ← Finset.smul_sum,
    ← Finset.sum_apply, sum_trace_smul]
  simp [smul_smul, sq]

/-- **Orthogonality of the block characters**:
`∑_a χᵢ(a) χⱼ(a⁻¹) = |G| δᵢⱼ`.  In particular distinct blocks carry inequivalent
representations. -/
theorem character_orthogonality (i j : ι) :
    ∑ a, (blockRep φ a i).trace * (blockRep φ a⁻¹ j).trace
      = if i = j then (Fintype.card G : k) else 0 := by
  classical
  have hd : (Fintype.card (m j) : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ r : m i, ∑ a, ∑ q, blockRep φ a i r r * blockRep φ a⁻¹ j q q
      = ∑ q, (Fintype.card G : k) / (Fintype.card (m j) : k) *
          (Pi.single j (Matrix.single q q (1 : k)) : Π i, Matrix (m i) (m i) k) i r r := by
    intro r
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => schur_orthogonality φ i j r r q q
  rw [Finset.sum_congr rfl fun r _ => h1 r]
  by_cases h : i = j
  · subst h
    simp only [Pi.single_eq_same, Matrix.single_apply, and_self, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  · simp [h]

omit [CharZero k] [Fintype ι] [∀ i, Nonempty (m i)] in
/-- **Burnside**: the matrices `ρᵢ(a)`, `a ∈ G`, span the full matrix algebra of block `i`;
in particular the block representations are (absolutely) irreducible. -/
theorem span_range_blockRep (i : ι) :
    Submodule.span k (Set.range fun a : G => blockRep φ a i) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  set x := φ.symm (Pi.single i M) with hx
  have h1 : Pi.single i M = φ x := by simp [hx]
  have h2 : M = ∑ a, x.coeff a • blockRep φ a i := by
    have h3 := congrFun h1 i
    rw [Pi.single_eq_same] at h3
    rw [h3]
    conv_lhs => rw [eq_sum_coeff_smul_single x]
    simp only [map_sum, map_smul, blockRep_apply, Finset.sum_apply, Pi.smul_apply]
  rw [h2]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end schur

/-! ## The commutator sum and the count -/

section count

variable (k : Type*) [Field k] (G : Type*) [Group G] [Fintype G]

/-- The commutator sum `K = ∑_{a,b} ⁅a,b⁆` in the group algebra. -/
noncomputable def commSum : MonoidAlgebra k G := ∑ p : G × G, single ⁅p.1, p.2⁆ 1

variable {k G}

omit [Fintype G] in
/-- Powers of a sum of group elements. -/
theorem sum_single_pow {P : Type*} [Fintype P] (c : P → G) (g : ℕ) :
    (∑ p, single (c p) (1 : k)) ^ g
      = ∑ f : Fin g → P, single (List.ofFn fun i => c (f i)).prod 1 := by
  induction g with
  | zero => simp [MonoidAlgebra.one_def]
  | succ g ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ => P) _ _ fun x => ?_
    simp [List.ofFn_succ, Fin.consEquiv]

/-- The number of `g`-tuples of pairs with `∏ ⁅aᵢ,bᵢ⁆ = 1` is the coefficient of `1` in `K^g`. -/
theorem coeff_one_commSum_pow [DecidableEq G] (g : ℕ) :
    (commSum k G ^ g).coeff 1 = (Fintype.card (HomTuples G g) : k) := by
  rw [commSum, sum_single_pow, MonoidAlgebra.coeff_sum, Finset.sum_apply',
    Fintype.card_subtype, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [Finsupp.single_apply]

end count

/-! ## The formula for a general Wedderburn decomposition -/

section main

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] [∀ i, Nonempty (m i)]
variable (φ : MonoidAlgebra k G ≃ₐ[k] Π i, Matrix (m i) (m i) k)

/-- `K = ∑_{a,b} ⁅a,b⁆` acts on block `i` as the scalar `(|G|/dᵢ)²`. -/
theorem map_commSum (i : ι) :
    φ (commSum k G) i
      = ((Fintype.card G : k) / (Fintype.card (m i) : k)) ^ 2 • (1 : Matrix (m i) (m i) k) := by
  rw [← sum_commutator_apply φ i]
  refine congrFun ?_ i
  rw [commSum, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [commutatorElement_def, ← blockRep_apply, map_mul, map_mul, map_mul]

include φ in
/-- The coefficient of `1` in `K^g` is `|G|^{2g-1} ∑ᵢ dᵢ^{2-2g}`. -/
theorem coeff_one_commSum_pow_eq (g : ℕ) :
    (commSum k G ^ g).coeff 1 = (Fintype.card G : k) ^ (2 * (g : ℤ) - 1) *
      ∑ i, (Fintype.card (m i) : k) ^ (2 - 2 * (g : ℤ)) := by
  have hG : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd : ∀ i, (Fintype.card (m i) : k) ≠ 0 :=
    fun i => Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := card_mul_coeff_one φ (commSum k G ^ g)
  have h2 : ∀ i, (φ (commSum k G ^ g) i).trace
      = (((Fintype.card G : k) / (Fintype.card (m i) : k)) ^ 2) ^ g *
          (Fintype.card (m i) : k) := by
    intro i
    rw [map_pow, Pi.pow_apply, map_commSum, smul_pow, one_pow, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => by rw [h2 i]] at h
  have h3 : (commSum k G ^ g).coeff 1 = (∑ i, (Fintype.card (m i) : k) *
      ((((Fintype.card G : k) / (Fintype.card (m i) : k)) ^ 2) ^ g *
          (Fintype.card (m i) : k))) / (Fintype.card G : k) :=
    eq_div_of_mul_eq hG (by rw [mul_comm]; exact h)
  rw [h3, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : ∀ c : k, c ^ (2 * (g : ℤ)) = (c ^ 2) ^ g := by
    intro c
    rw [← pow_mul, ← zpow_natCast]
    push_cast
    rfl
  rw [zpow_sub_one₀ hG, zpow_sub₀ (hd i), e1, e1, div_pow, div_pow]
  have := hd i
  field_simp

variable [DecidableEq G]

include φ in
/-- **Frobenius–Mednykh formula** for a Wedderburn decomposition
`φ : k[G] ≃ₐ[k] Π i, Matrix (m i) (m i) k` with arbitrary finite index types, over a field `k`
of characteristic zero: for all `g : ℕ`,
`#{(aᵢ,bᵢ)_{i<g} : ∏ ⁅aᵢ,bᵢ⁆ = 1} = |G|^{2g-1} ∑ᵢ dᵢ^{2-2g}` with `dᵢ = #(m i)`. -/
theorem card_homTuples_of_algEquiv (g : ℕ) :
    (Fintype.card (HomTuples G g) : k) = (Fintype.card G : k) ^ (2 * (g : ℤ) - 1) *
      ∑ i, (Fintype.card (m i) : k) ^ (2 - 2 * (g : ℤ)) := by
  rw [← coeff_one_commSum_pow, coeff_one_commSum_pow_eq φ]

include φ in
/-- The Frobenius–Mednykh formula as an identity of rational numbers. -/
theorem card_homTuples_rat_of_algEquiv (g : ℕ) :
    (Fintype.card (HomTuples G g) : ℚ) = (Fintype.card G : ℚ) ^ (2 * (g : ℤ) - 1) *
      ∑ i, (Fintype.card (m i) : ℚ) ^ (2 - 2 * (g : ℤ)) := by
  apply Rat.cast_injective (α := k)
  push_cast
  exact card_homTuples_of_algEquiv φ g

omit [∀ i, Nonempty (m i)] [DecidableEq G] in
include φ in
/-- `∑ᵢ dᵢ² = |G|`. -/
theorem sum_sq_card_of_algEquiv : ∑ i, Fintype.card (m i) ^ 2 = Fintype.card G := by
  have h := card_mul_coeff_one φ 1
  have h1 : φ 1 = 1 := map_one φ
  rw [h1] at h
  simp only [Pi.one_apply, Matrix.trace_one, MonoidAlgebra.coeff_one_one, mul_one] at h
  apply Nat.cast_injective (R := k)
  rw [h]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by ring

include φ in
/-- The number of blocks of a Wedderburn decomposition of `k[G]` is the number of conjugacy
classes of `G`. -/
theorem card_index_eq_card_conjClasses : Fintype.card ι = Fintype.card (ConjClasses G) := by
  have h := card_homTuples_of_algEquiv φ 1
  rw [card_homTuples_one] at h
  have h' : (Fintype.card (ConjClasses G) * Fintype.card G : ℕ)
      = Fintype.card ι * Fintype.card G := by
    apply Nat.cast_injective (R := k)
    rw [h]
    simp [mul_comm]
  exact (Nat.eq_of_mul_eq_mul_right Fintype.card_pos h').symm

end main

/-! ## The trivial representation -/

section trivial

variable {k : Type*} [Field k] {G : Type*} [Group G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)]
variable (φ : MonoidAlgebra k G ≃ₐ[k] Π i, Matrix (m i) (m i) k)

/-- **The trivial representation**: every Wedderburn decomposition of `k[G]` has a block of
dimension one on which `G` acts trivially. -/
theorem exists_trivial_block :
    ∃ i, Fintype.card (m i) = 1 ∧ ∀ a : G, blockRep φ a i = 1 := by
  classical
  -- the augmentation `k[G] → k`, transported to the product of matrix algebras
  let ε : (Π i, Matrix (m i) (m i) k) →ₐ[k] k :=
    (MonoidAlgebra.lift k k G (1 : G →* k)).comp (φ.symm : _ →ₐ[k] _)
  have hε : ∀ a : G, ε (blockRep φ a) = 1 := by
    intro a
    simp [ε, blockRep_apply]
  have hsum : (∑ i, Pi.single i (1 : Matrix (m i) (m i) k) : Π i, Matrix (m i) (m i) k) = 1 :=
    Finset.univ_sum_single 1
  obtain ⟨i, hi⟩ : ∃ i, ε (Pi.single i 1) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := map_one ε
    rw [← hsum, map_sum, Finset.sum_eq_zero fun i _ => h i] at h1
    exact zero_ne_one h1
  have horth : ∀ j, j ≠ i → ε (Pi.single j 1) = 0 := by
    intro j hj
    have h0 : (Pi.single j 1 * Pi.single i 1 : Π i, Matrix (m i) (m i) k) = 0 := by
      funext l
      by_cases hl : l = i
      · subst hl
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp [Pi.single_eq_of_ne hl]
    have : ε (Pi.single j 1) * ε (Pi.single i 1) = 0 := by rw [← map_mul, h0, map_zero]
    exact (mul_eq_zero.mp this).resolve_right hi
  have hi1 : ε (Pi.single i 1) = 1 := by
    have h1 := map_one ε
    rw [← hsum, map_sum, Finset.sum_eq_single i (fun j _ hj => horth j hj) (by simp)] at h1
    exact h1
  -- a diagonal matrix unit of block `i` on which `ε` does not vanish
  obtain ⟨j, hj⟩ : ∃ j, ε (Pi.single i (Matrix.single j j 1)) ≠ 0 := by
    by_contra h
    push Not at h
    apply hi
    have : (Pi.single i 1 : Π i, Matrix (m i) (m i) k)
        = ∑ j, Pi.single i (Matrix.single j j (1 : k)) := by
      rw [← Matrix.sum_single_one]
      exact map_sum (LinearMap.single k (fun i => Matrix (m i) (m i) k) i) _ _
    rw [this, map_sum, Finset.sum_eq_zero fun j _ => h j]
  -- block `i` is one-dimensional
  have hsub : ∀ l : m i, l = j := by
    intro l
    by_contra hne
    have e1 : ε (Pi.single i (Matrix.single j j 1)) = ε (Pi.single i (Matrix.single l l 1)) := by
      have a1 : (Pi.single i (Matrix.single j j (1 : k)) : Π i, Matrix (m i) (m i) k)
          = Pi.single i (Matrix.single j l 1) * Pi.single i (Matrix.single l j 1) := by
        rw [← Pi.single_mul, Matrix.single_mul_single_same, mul_one]
      have a2 : (Pi.single i (Matrix.single l l (1 : k)) : Π i, Matrix (m i) (m i) k)
          = Pi.single i (Matrix.single l j 1) * Pi.single i (Matrix.single j l 1) := by
        rw [← Pi.single_mul, Matrix.single_mul_single_same, mul_one]
      rw [a1, a2, map_mul, map_mul, mul_comm]
    have e2 : ε (Pi.single i (Matrix.single j j 1)) * ε (Pi.single i (Matrix.single l l 1))
        = 0 := by
      have h0 : Matrix.single j j (1 : k) * Matrix.single l l (1 : k) = 0 :=
        Matrix.single_mul_single_of_ne (c := (1 : k)) j j l (Ne.symm hne) 1
      rw [← map_mul, ← Pi.single_mul, h0, Pi.single_zero, map_zero]
    rw [← e1] at e2
    exact hj (mul_self_eq_zero.mp e2)
  have hcard : Fintype.card (m i) = 1 := Fintype.card_eq_one_iff.mpr ⟨j, hsub⟩
  refine ⟨i, hcard, fun a => ?_⟩
  -- `ρᵢ(a)` is a `1 × 1` matrix `c • 1`, and `c = ε (ρ(a)) = 1`
  have hscal : blockRep φ a i = (blockRep φ a i j j) • (1 : Matrix (m i) (m i) k) := by
    ext r s
    rw [hsub r, hsub s]
    simp
  have h2 : ε (blockRep φ a) = blockRep φ a i j j := by
    have : blockRep φ a = ∑ l, blockRep φ a * Pi.single l 1 := by
      rw [← Finset.mul_sum, hsum, mul_one]
    conv_lhs => rw [this]
    rw [map_sum, Finset.sum_eq_single i]
    · rw [← Pi.single_mul_right, mul_one]
      conv_lhs => rw [hscal]
      rw [Pi.single_smul, map_smul, hi1, smul_eq_mul, mul_one]
    · intro l _ hl
      rw [map_mul, horth l hl, mul_zero]
    · simp
  rw [hscal, ← h2, hε, one_smul]

end trivial

/-! ## The blocks are the irreducible representations -/

section irreducible

variable {k : Type*} [Field k] {G : Type*} [Group G]
variable {ι : Type*} {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
variable (φ : MonoidAlgebra k G ≃ₐ[k] Π i, Matrix (m i) (m i) k)

/-- The representation of `G` on `k^{dᵢ}` given by block `i` of a Wedderburn decomposition. -/
noncomputable def blockRepresentation (i : ι) : Representation k G (m i → k) where
  toFun a := Matrix.toLin' (blockRep φ a i)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' a b := by simp [Matrix.toLin'_mul, Module.End.mul_eq_comp]

theorem blockRepresentation_apply (i : ι) (a : G) (v : m i → k) :
    blockRepresentation φ i a v = blockRep φ a i *ᵥ v := rfl

/-- The character of the block representation is the matrix trace. -/
theorem character_blockRepresentation (i : ι) (a : G) :
    (blockRepresentation φ i).character a = (blockRep φ a i).trace := by
  simp [Representation.character, blockRepresentation]

/-- The block representations are irreducible (in the sense of Mathlib's
`Representation.IsIrreducible`: no proper nonzero subrepresentation). -/
theorem isIrreducible_blockRepresentation [Fintype G] [DecidableEq ι] (i : ι) [Nonempty (m i)] :
    (blockRepresentation φ i).IsIrreducible := by
  classical
  have key : ∀ (W : Subrepresentation (blockRepresentation φ i)) (M : Matrix (m i) (m i) k)
      (w : m i → k), w ∈ W.toSubmodule → M *ᵥ w ∈ W.toSubmodule := by
    intro W M w hw
    have hM : M ∈ Submodule.span k (Set.range fun a : G => blockRep φ a i) := by
      rw [span_range_blockRep]; trivial
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact W.apply_mem_toSubmodule a hw
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Matrix.add_mulVec]
      exact W.toSubmodule.add_mem hx hy
    | smul c x _ hx =>
      rw [Matrix.smul_mulVec]
      exact W.toSubmodule.smul_mem c hx
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · intro h
    have h' : (⊥ : Submodule k (m i → k)) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top h'
  · by_cases hW : W.toSubmodule = ⊥
    · left
      exact Subrepresentation.toSubmodule_injective hW
    · right
      apply Subrepresentation.toSubmodule_injective
      change W.toSubmodule = ⊤
      obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hW
      obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
        by_contra h
        push Not at h
        exact hw0 (funext h)
      rw [eq_top_iff]
      intro v _
      have := key W (Matrix.vecMulVec v (Pi.single j (w j)⁻¹)) w hw
      rw [Matrix.vecMulVec_mulVec] at this
      simpa [hj] using this

/-- Distinct blocks carry inequivalent representations. -/
theorem isEmpty_equiv_blockRepresentation_of_ne [CharZero k] [Fintype G] [Fintype ι]
    [DecidableEq ι] [∀ i, Nonempty (m i)] {i j : ι} (h : i ≠ j) :
    IsEmpty ((blockRepresentation φ i).Equiv (blockRepresentation φ j)) := by
  constructor
  intro e
  have hchar := Representation.char_iso e
  have h1 := character_orthogonality φ i j
  have h2 := character_orthogonality φ j j
  rw [ite_eq_right h] at h1
  rw [ite_eq_left rfl] at h2
  have : ∑ a, (blockRep φ a i).trace * (blockRep φ a⁻¹ j).trace
      = ∑ a, (blockRep φ a j).trace * (blockRep φ a⁻¹ j).trace := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← character_blockRepresentation, ← character_blockRepresentation φ j a, hchar]
  rw [h1, h2] at this
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) this.symm

/-- Every irreducible representation of `G` over `k` (on any `k`-vector space `V`) is equivalent
to a block representation. -/
theorem exists_equiv_blockRepresentation [Fintype G] [Fintype ι] [DecidableEq ι]
    [∀ i, Nonempty (m i)] {V : Type*} [AddCommGroup V] [Module k V]
    (σ : Representation k G V) [σ.IsIrreducible] :
    ∃ i, Nonempty ((blockRepresentation φ i).Equiv σ) := by
  classical
  let Ψ : (Π i, Matrix (m i) (m i) k) →ₐ[k] Module.End k V :=
    σ.asAlgebraHom.comp (φ.symm : _ →ₐ[k] _)
  have hΨ : ∀ a, Ψ (blockRep φ a) = σ a := by
    intro a
    simp [Ψ, blockRep_apply]
  -- `V` is nontrivial
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra h
    push Not at h
    have : (⊥ : Subrepresentation σ) = ⊤ := by
      apply Subrepresentation.toSubmodule_injective
      change (⊥ : Submodule k V) = ⊤
      ext x
      simp [h x]
    exact bot_ne_top this
  -- decomposition of `1` into diagonal matrix units
  have hone : (1 : Π i, Matrix (m i) (m i) k)
      = ∑ i, ∑ j, Pi.single i (Matrix.single j j (1 : k)) := by
    rw [← Finset.univ_sum_single (1 : Π i, Matrix (m i) (m i) k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.one_apply, ← Matrix.sum_single_one]
    exact map_sum (LinearMap.single k (fun i => Matrix (m i) (m i) k) i) _ _
  obtain ⟨i, j, hij⟩ : ∃ i j, Ψ (Pi.single i (Matrix.single j j 1)) v ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    have h1 : Ψ 1 v = v := by rw [map_one]; rfl
    rw [← h1, hone, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun j _ => h i j
  obtain ⟨w, hw⟩ : ∃ w, w = Ψ (Pi.single i (Matrix.single j j 1)) v := ⟨_, rfl⟩
  -- the intertwiner `c ↦ Ψ(column matrix of c) w`
  let T : (m i → k) →ₗ[k] V :=
    { toFun := fun c => Ψ (Pi.single i (Matrix.vecMulVec c (Pi.single j 1))) w
      map_add' := fun c c' => by
        rw [Matrix.add_vecMulVec, Pi.single_add, map_add, LinearMap.add_apply]
      map_smul' := fun a c => by
        rw [Matrix.smul_vecMulVec, Pi.single_smul, map_smul, LinearMap.smul_apply]
        rfl }
  have hT : ∀ (a : G) (c : m i → k), T (blockRepresentation φ i a c) = σ a (T c) := by
    intro a c
    change Ψ (Pi.single i (Matrix.vecMulVec (blockRep φ a i *ᵥ c) (Pi.single j 1))) w
      = σ a (Ψ (Pi.single i (Matrix.vecMulVec c (Pi.single j 1))) w)
    rw [← hΨ a, ← mul_apply_eq_comp (Ψ (blockRep φ a)), ← map_mul, ← Matrix.mul_vecMulVec,
      Pi.single_mul_right]
  have hT0 : T (Pi.single j 1) ≠ 0 := by
    change Ψ (Pi.single i (Matrix.vecMulVec (Pi.single j 1) (Pi.single j 1))) w ≠ 0
    have e1 : Matrix.vecMulVec (Pi.single j (1 : k)) (Pi.single j (1 : k))
        = Matrix.single j j (1 : k) := by
      ext r s
      rw [Matrix.vecMulVec_apply, Matrix.single_apply, Pi.single_apply, Pi.single_apply]
      by_cases h1 : r = j
      · by_cases h2 : s = j
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.symm, h2.symm⟩, mul_one]
        · rw [ite_eq_right h2, mul_zero, ite_eq_right (fun h => h2 h.2.symm)]
      · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1.symm)]
    rw [e1, hw, ← mul_apply_eq_comp (Ψ (Pi.single i (Matrix.single j j 1))), ← map_mul,
      ← Pi.single_mul, Matrix.single_mul_single_same, mul_one]
    exact hij
  have hirr := isIrreducible_blockRepresentation φ i
  let f : Representation.IntertwiningMap (blockRepresentation φ i) σ :=
    T.intertwiningMap_of_isIntertwiningMap _ _ hT
  rcases Representation.IsIrreducible.bijective_or_eq_zero f with hf | hf
  · exact ⟨i, ⟨f.ofBijective hf⟩⟩
  · exact absurd (by rw [hf]; rfl : f (Pi.single j 1) = 0) hT0

/-- **Classification of the irreducible representations**: every irreducible representation of
`G` over `k` is equivalent to exactly one block representation.  Hence the blocks of a
Wedderburn decomposition of `k[G]` enumerate the irreducible representations of `G` up to
equivalence, each exactly once, and `dᵢ` is the dimension of the `i`-th one. -/
theorem existsUnique_equiv_blockRepresentation [CharZero k] [Fintype G] [Fintype ι]
    [DecidableEq ι] [∀ i, Nonempty (m i)] {V : Type*} [AddCommGroup V] [Module k V]
    (σ : Representation k G V) [σ.IsIrreducible] :
    ∃! i, Nonempty ((blockRepresentation φ i).Equiv σ) := by
  obtain ⟨i, ⟨e⟩⟩ := exists_equiv_blockRepresentation φ σ
  refine ⟨i, ⟨e⟩, fun j ⟨e'⟩ => ?_⟩
  by_contra hne
  exact (isEmpty_equiv_blockRepresentation_of_ne φ hne).false (e'.trans e.symm)

end irreducible

/-! ## Bounds for a general Wedderburn decomposition -/

section bounds

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] [∀ i, Nonempty (m i)]
variable (φ : MonoidAlgebra k G ≃ₐ[k] Π i, Matrix (m i) (m i) k)

include φ in
/-- For `g ≥ 1`: `|G|^{2g-1} ≤ #Hom(π₁(Σ_g), G) ≤ |G|^{2g-1} k(G)`.  The lower bound is the
contribution of the trivial representation alone; the upper bound uses `dᵢ ≥ 1`. -/
theorem card_homTuples_bounds_of_algEquiv {g : ℕ} (hg : 1 ≤ g) :
    Fintype.card G ^ (2 * g - 1) ≤ Fintype.card (HomTuples G g) ∧
      Fintype.card (HomTuples G g)
        ≤ Fintype.card G ^ (2 * g - 1) * Fintype.card (ConjClasses G) := by
  have h := card_homTuples_rat_of_algEquiv φ g
  have hpow : (Fintype.card G : ℚ) ^ (2 * (g : ℤ) - 1)
      = ((Fintype.card G ^ (2 * g - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_pow, ← zpow_natCast]
    congr 1
    omega
  obtain ⟨i₀, hi₀, -⟩ := exists_trivial_block φ
  have hterm : ∀ i, (0 : ℚ) ≤ (Fintype.card (m i) : ℚ) ^ (2 - 2 * (g : ℤ)) ∧
      (Fintype.card (m i) : ℚ) ^ (2 - 2 * (g : ℤ)) ≤ 1 := by
    intro i
    have h1 : (1 : ℚ) ≤ Fintype.card (m i) := by exact_mod_cast Fintype.card_pos
    exact ⟨zpow_nonneg (by positivity) _, zpow_le_one_of_nonpos₀ h1 (by omega)⟩
  have hlow : (1 : ℚ) ≤ ∑ i, (Fintype.card (m i) : ℚ) ^ (2 - 2 * (g : ℤ)) := by
    calc (1 : ℚ) = (Fintype.card (m i₀) : ℚ) ^ (2 - 2 * (g : ℤ)) := by rw [hi₀]; simp
      _ ≤ _ := Finset.single_le_sum (fun i _ => (hterm i).1) (Finset.mem_univ i₀)
  have hup : ∑ i, (Fintype.card (m i) : ℚ) ^ (2 - 2 * (g : ℤ))
      ≤ Fintype.card (ConjClasses G) := by
    rw [← card_index_eq_card_conjClasses φ]
    calc _ ≤ ∑ _i : ι, (1 : ℚ) := Finset.sum_le_sum fun i _ => (hterm i).2
      _ = _ := by simp
  rw [hpow] at h
  have hGpos : (0 : ℚ) ≤ ((Fintype.card G ^ (2 * g - 1) : ℕ) : ℚ) := by positivity
  constructor
  · have : ((Fintype.card G ^ (2 * g - 1) : ℕ) : ℚ) ≤ (Fintype.card (HomTuples G g) : ℚ) := by
      rw [h]
      exact le_mul_of_one_le_right hGpos hlow
    exact_mod_cast this
  · have : (Fintype.card (HomTuples G g) : ℚ)
        ≤ ((Fintype.card G ^ (2 * g - 1) * Fintype.card (ConjClasses G) : ℕ) : ℚ) := by
      rw [h, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hup hGpos
    exact_mod_cast this

end bounds

/-! ## The blueprint form: blocks `Matrix (Fin (d i)) (Fin (d i)) k`, `i : Fin n` -/

section fin

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {n : ℕ} {d : Fin n → ℕ}
variable (φ : MonoidAlgebra k G ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)

/-- **Maschke + Wedderburn–Artin**: over an algebraically closed field `k` of characteristic
zero, the group algebra of a finite group is a product of matrix algebras
`k[G] ≃ₐ[k] Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) k` with all `d i > 0`. -/
theorem exists_wedderburn (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Type*) [Group G] [Finite G] :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, 0 < d i) ∧
      Nonempty (MonoidAlgebra k G ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨n, d, hd, h⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k (MonoidAlgebra k G)
  exact ⟨n, d, fun i => Nat.pos_of_ne_zero (hd i).ne, h⟩

include φ in
/-- **Frobenius–Mednykh formula** (the character formula for covers quoted in Sec. S6, for an
arbitrary finite group `G`).  If `k[G] ≃ₐ[k] Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) k`
with all `d i > 0` and `k` of characteristic zero, then for every genus `g : ℕ`

`#{(aᵢ,bᵢ)_{i<g} : ∏ᵢ ⁅aᵢ,bᵢ⁆ = 1} = |G|^{2g-1} ∑ᵢ dᵢ^{2-2g}`

(an identity in `k`, with integer powers `zpow`).  The left-hand side is
`#Hom(π₁(Σ_g), G)`. -/
theorem mednykh_formula (hd : ∀ i, 0 < d i) (g : ℕ) :
    (Fintype.card (HomTuples G g) : k) = (Fintype.card G : k) ^ (2 * (g : ℤ) - 1) *
      ∑ i, (d i : k) ^ (2 - 2 * (g : ℤ)) := by
  have : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hd i⟩⟩
  simpa using card_homTuples_of_algEquiv φ g

include φ in
/-- The Frobenius–Mednykh formula as an identity of rational numbers. -/
theorem mednykh_formula_rat (hd : ∀ i, 0 < d i) (g : ℕ) :
    (Fintype.card (HomTuples G g) : ℚ) = (Fintype.card G : ℚ) ^ (2 * (g : ℤ) - 1) *
      ∑ i, (d i : ℚ) ^ (2 - 2 * (g : ℤ)) := by
  have : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hd i⟩⟩
  simpa using card_homTuples_rat_of_algEquiv φ g

include φ in
/-- The Frobenius–Mednykh formula for `g ≥ 1` with natural-number powers:
`#Hom(π₁(Σ_g), G) = |G|^{2g-1} ∑ᵢ 1/dᵢ^{2g-2}`. -/
theorem mednykh_formula_pos (hd : ∀ i, 0 < d i) {g : ℕ} (hg : 1 ≤ g) :
    (Fintype.card (HomTuples G g) : k) = (Fintype.card G : k) ^ (2 * g - 1) *
      ∑ i, ((d i : k) ^ (2 * g - 2))⁻¹ := by
  rw [mednykh_formula φ hd g]
  have e1 : (2 * (g : ℤ) - 1) = ((2 * g - 1 : ℕ) : ℤ) := by omega
  have e2 : (2 - 2 * (g : ℤ)) = -((2 * g - 2 : ℕ) : ℤ) := by omega
  rw [e1, e2, zpow_natCast]
  simp only [zpow_neg, zpow_natCast]

include φ in
/-- The Frobenius–Mednykh formula in the normalisation of the paper (Sec. S6):
`#Hom(π₁(Σ_g), G) / |G|^g = |G|^{g-1} ∑ᵢ dᵢ^{2-2g}` for `g ≥ 1`. -/
theorem mednykh_formula_normalised (hd : ∀ i, 0 < d i) {g : ℕ} (hg : 1 ≤ g) :
    (Fintype.card (HomTuples G g) : k) / (Fintype.card G : k) ^ g
      = (Fintype.card G : k) ^ (g - 1) * ∑ i, (d i : k) ^ (2 - 2 * (g : ℤ)) := by
  have hG : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mednykh_formula φ hd g, div_eq_iff (pow_ne_zero g hG)]
  have e1 : (2 * (g : ℤ) - 1) = ((g - 1 + g : ℕ) : ℤ) := by omega
  rw [e1, zpow_natCast, pow_add]
  ring

omit [DecidableEq G] in
include φ in
/-- `∑ᵢ dᵢ² = |G|`. -/
theorem sum_sq_dim : ∑ i, d i ^ 2 = Fintype.card G := by
  simpa using sum_sq_card_of_algEquiv φ

include φ in
/-- The number of blocks is the number `k(G)` of conjugacy classes of `G`. -/
theorem num_blocks_eq_card_conjClasses (hd : ∀ i, 0 < d i) :
    n = Fintype.card (ConjClasses G) := by
  have : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hd i⟩⟩
  simpa using card_index_eq_card_conjClasses φ

omit [CharZero k] [Fintype G] [DecidableEq G] in
include φ in
/-- The trivial representation: some block has dimension one. -/
theorem exists_dim_eq_one : ∃ i, d i = 1 := by
  obtain ⟨i, hi, -⟩ := exists_trivial_block φ
  exact ⟨i, by simpa using hi⟩

include φ in
/-- Genus one from the character formula: `#Hom(π₁(T²), G) = |G| · n`, `n` the number of
blocks (irreducible representations). -/
theorem mednykh_genus_one (hd : ∀ i, 0 < d i) :
    Fintype.card (HomTuples G 1) = Fintype.card G * n := by
  have h := mednykh_formula φ hd 1
  apply Nat.cast_injective (R := k)
  rw [h]
  simp

include φ in
/-- Genus two from the character formula: `#Hom(π₁(Σ₂), G) = |G|³ ∑ᵢ dᵢ⁻²`. -/
theorem mednykh_genus_two (hd : ∀ i, 0 < d i) :
    (Fintype.card (HomTuples G 2) : k) = (Fintype.card G : k) ^ 3 * ∑ i, ((d i : k) ^ 2)⁻¹ := by
  simpa using mednykh_formula_pos φ hd (g := 2) (by norm_num)

end fin

/-! ## Statements about `G` alone -/

section group

variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- **The Frobenius–Mednykh formula, bundled** (blueprint statement W6).  For every finite
group `G` there are `n : ℕ` and `d : Fin n → ℕ` with all `d i > 0` such that
* `ℂ[G] ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ` (the `d i` are the dimensions of the
  irreducible complex representations of `G`);
* `n = k(G)` is the number of conjugacy classes and `∑ dᵢ² = |G|`;
* some `d i = 1` (the trivial representation);
* for every genus `g : ℕ`, `#Hom(π₁(Σ_g), G) = |G|^{2g-1} ∑ᵢ dᵢ^{2-2g}` (integer powers). -/
theorem frobenius_mednykh :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, 0 < d i) ∧
      Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ∧
      n = Fintype.card (ConjClasses G) ∧ ∑ i, d i ^ 2 = Fintype.card G ∧ (∃ i, d i = 1) ∧
      ∀ g : ℕ, (Fintype.card (HomTuples G g) : ℂ)
        = (Fintype.card G : ℂ) ^ (2 * (g : ℤ) - 1) * ∑ i, (d i : ℂ) ^ (2 - 2 * (g : ℤ)) := by
  obtain ⟨n, d, hd, ⟨φ⟩⟩ := exists_wedderburn ℂ G
  exact ⟨n, d, hd, ⟨φ⟩, num_blocks_eq_card_conjClasses φ hd, sum_sq_dim φ, exists_dim_eq_one φ,
    mednykh_formula φ hd⟩

/-- **The Frobenius–Mednykh formula as a sum over irreducible representations** (the form
quoted in Sec. S6).  For every finite group `G` there are `n : ℕ`, `d : Fin n → ℕ` and complex
representations `ρ i` of `G` on `ℂ^{d i}` such that
* every `ρ i` is irreducible, and every irreducible complex representation of `G` (on any
  complex vector space `V`) is equivalent to `ρ i` for exactly one `i`: the `ρ i` are the
  irreducible representations `R` of `G`, and `d i = dim R`;
* there are `n = k(G)` of them (the number of conjugacy classes; `p(N)` for `G = S_N`);
* one of them is the trivial representation, of dimension `1`;
* for every genus `g : ℕ`, `#Hom(π₁(Σ_g), G) = |G|^{2g-1} ∑_R (dim R)^{2-2g}`. -/
theorem frobenius_mednykh_irreducible :
    ∃ (n : ℕ) (d : Fin n → ℕ) (ρ : ∀ i, Representation ℂ G (Fin (d i) → ℂ)),
      (∀ i, (ρ i).IsIrreducible) ∧
      (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ G V),
        σ.IsIrreducible → ∃! i, Nonempty ((ρ i).Equiv σ)) ∧
      n = Fintype.card (ConjClasses G) ∧
      (∃ i, d i = 1 ∧ ∀ a, ρ i a = 1) ∧
      ∀ g : ℕ, (Fintype.card (HomTuples G g) : ℂ)
        = (Fintype.card G : ℂ) ^ (2 * (g : ℤ) - 1) * ∑ i, (d i : ℂ) ^ (2 - 2 * (g : ℤ)) := by
  obtain ⟨n, d, hd, ⟨φ⟩⟩ := exists_wedderburn ℂ G
  have : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hd i⟩⟩
  refine ⟨n, d, blockRepresentation φ, fun i => isIrreducible_blockRepresentation φ i,
    fun V _ _ σ hσ => ?_, num_blocks_eq_card_conjClasses φ hd, ?_, mednykh_formula φ hd⟩
  · have := hσ
    exact existsUnique_equiv_blockRepresentation φ σ
  · obtain ⟨i, hi, htriv⟩ := exists_trivial_block φ
    refine ⟨i, by simpa using hi, fun a => LinearMap.ext fun v => ?_⟩
    rw [blockRepresentation_apply, htriv a, Matrix.one_mulVec]
    rfl

/-- For every `g ≥ 1`: `|G|^{2g-1} ≤ #Hom(π₁(Σ_g), G) ≤ |G|^{2g-1} k(G)`.
The lower bound is the contribution of the trivial representation; the upper bound holds
because there are `k(G)` irreducible representations, each of dimension at least one. -/
theorem card_homTuples_bounds {g : ℕ} (hg : 1 ≤ g) :
    Fintype.card G ^ (2 * g - 1) ≤ Fintype.card (HomTuples G g) ∧
      Fintype.card (HomTuples G g)
        ≤ Fintype.card G ^ (2 * g - 1) * Fintype.card (ConjClasses G) := by
  obtain ⟨n, d, hd, ⟨φ⟩⟩ := exists_wedderburn ℂ G
  have : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hd i⟩⟩
  exact card_homTuples_bounds_of_algEquiv φ hg

/-- **Genus two** ("the trivial representation alone contributes `N!`, and the total weight lies
between `N!` and `N! p(N)`"): `|G|³ ≤ #Hom(π₁(Σ₂), G) ≤ |G|³ k(G)`. -/
theorem card_homTuples_two_bounds :
    Fintype.card G ^ 3 ≤ Fintype.card (HomTuples G 2) ∧
      Fintype.card (HomTuples G 2) ≤ Fintype.card G ^ 3 * Fintype.card (ConjClasses G) :=
  card_homTuples_bounds G (g := 2) (by norm_num)

/-- Genus one on the type of commuting pairs used in `Combinatorics/SurfaceGroupCount.lean`:
`#{(a,b) : ab = ba} = k(G) |G|`. -/
theorem card_commuting_pairs_eq :
    Fintype.card {p : G × G // p.1 * p.2 = p.2 * p.1}
      = Fintype.card (ConjClasses G) * Fintype.card G := by
  rw [← card_homTuples_one G]
  exact Fintype.card_congr (((homTuplesOneEquiv G).trans
    (Equiv.subtypeEquivRight fun _ => Iff.rfl)).symm)

/-- Genus two on the type of quadruples used in `Combinatorics/SurfaceGroupCount.lean`:
`|G|³ ≤ #{(a,b,c,d) : ⁅a,b⁆⁅c,d⁆ = 1} ≤ |G|³ k(G)`. -/
theorem card_genus_two_bounds :
    Fintype.card G ^ 3
        ≤ Fintype.card {q : G × G × G × G // ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1} ∧
      Fintype.card {q : G × G × G × G // ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1}
        ≤ Fintype.card G ^ 3 * Fintype.card (ConjClasses G) := by
  rw [← Fintype.card_congr (homTuplesTwoEquiv G)]
  exact card_homTuples_two_bounds G

end group

/-! ## The symmetric group: the statements of Sec. S6 -/

section symmetric

/-- **The character formula for covers** as displayed in Sec. S6:

`# Hom(π₁(Σ_g), S_N) / (N!)^g = (N!)^{g-1} ∑_R (dim R)^{2-2g}`  (`g ≥ 1`),

"where `R` ranges over the irreducible representations of `S_N`.  There are `p(N)` such
representations, each of dimension at least one."  Here the `ρ i` (on `ℂ^{d i}`) are irreducible
and every irreducible complex representation of `S_N` is equivalent to exactly one of them;
there are `n = k(S_N)` of them (`= p(N)`, see `Combinatorics.card_conjClasses_perm`), each of
dimension `d i ≥ 1`, and one of them is the trivial representation. -/
theorem symmetric_group_formula (N : ℕ) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (ρ : ∀ i, Representation ℂ (Equiv.Perm (Fin N)) (Fin (d i) → ℂ)),
      (∀ i, (ρ i).IsIrreducible) ∧
      (∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
        (σ : Representation ℂ (Equiv.Perm (Fin N)) V),
        σ.IsIrreducible → ∃! i, Nonempty ((ρ i).Equiv σ)) ∧
      n = Fintype.card (ConjClasses (Equiv.Perm (Fin N))) ∧ (∀ i, 1 ≤ d i) ∧
      (∃ i, d i = 1 ∧ ∀ a, ρ i a = 1) ∧
      ∀ g : ℕ, 1 ≤ g →
        (Fintype.card (HomTuples (Equiv.Perm (Fin N)) g) : ℂ) / (N.factorial : ℂ) ^ g
          = (N.factorial : ℂ) ^ (g - 1) * ∑ i, (d i : ℂ) ^ (2 - 2 * (g : ℤ)) := by
  obtain ⟨n, d, hd, ⟨φ⟩⟩ := exists_wedderburn ℂ (Equiv.Perm (Fin N))
  have : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hd i⟩⟩
  refine ⟨n, d, blockRepresentation φ, fun i => isIrreducible_blockRepresentation φ i,
    fun V _ _ σ hσ => ?_, num_blocks_eq_card_conjClasses φ hd, hd, ?_, fun g hg => ?_⟩
  · have := hσ
    exact existsUnique_equiv_blockRepresentation φ σ
  · obtain ⟨i, hi, htriv⟩ := exists_trivial_block φ
    refine ⟨i, by simpa using hi, fun a => LinearMap.ext fun v => ?_⟩
    rw [blockRepresentation_apply, htriv a, Matrix.one_mulVec]
    rfl
  · have h := mednykh_formula_normalised φ hd hg
    rwa [Fintype.card_perm, Fintype.card_fin] at h

/-- "The torus gives `p(N)`": `#Hom(π₁(T²), S_N) = N! · k(S_N)`, and `k(S_N) = p(N)`
(`Combinatorics.card_conjClasses_perm`). -/
theorem symmetric_group_torus (N : ℕ) :
    Fintype.card (HomTuples (Equiv.Perm (Fin N)) 1)
      = N.factorial * Fintype.card (ConjClasses (Equiv.Perm (Fin N))) := by
  rw [card_homTuples_one, Fintype.card_perm, Fintype.card_fin, mul_comm]

/-- "At genus two the trivial representation alone contributes `N!`, and the total weight lies
between `N!` and `N! p(N)`": `(N!)² · N! ≤ #Hom(π₁(Σ₂), S_N) ≤ (N!)² · N! k(S_N)`. -/
theorem symmetric_group_genus_two (N : ℕ) :
    N.factorial ^ 2 * N.factorial ≤ Fintype.card (HomTuples (Equiv.Perm (Fin N)) 2) ∧
      Fintype.card (HomTuples (Equiv.Perm (Fin N)) 2)
        ≤ N.factorial ^ 2 * (N.factorial * Fintype.card (ConjClasses (Equiv.Perm (Fin N)))) := by
  have h := card_homTuples_two_bounds (Equiv.Perm (Fin N))
  rw [Fintype.card_perm, Fintype.card_fin] at h
  refine ⟨by rw [← pow_succ]; exact h.1, ?_⟩
  rw [← mul_assoc, ← pow_succ]
  exact h.2

end symmetric

end ImpurityBound.Combinatorics.Mednykh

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
formula), from scratch, on top of Mathlib's Maschke and Wedderburn–Artin theorems.

## Formulation

* `HomTuples G g` is the set of `g`-tuples of pairs `(aᵢ, bᵢ)` in `G` with
  `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`, i.e. `Hom(π₁(Σ_g), G)` for the standard presentation of the surface group
  (this identification is `Combinatorics.homSurfaceEquiv` of
  `Combinatorics/SurfaceGroupCount.lean`; the present file imports only Mathlib).
* The irreducible representations enter through the Wedderburn decomposition
  `ℂ[G] ≃ₐ[ℂ] Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ` (`exists_wedderburn`), whose blocks
  correspond to the irreducible representations `R`, with `d i = dim R`.  The formula is proved
  for *every* such decomposition, and over every field `k` of characteristic zero over which
  such a decomposition exists (it exists when `k` is algebraically closed).

## Main results (`n`, `d`, `φ` a Wedderburn decomposition of `k[G]`)

* `exists_wedderburn`: a decomposition exists (`k` algebraically closed of characteristic `0`).
* `num_blocks_eq_card_conjClasses`: `n = k(G)`, the number of conjugacy classes
  ("there are `p(N)` such representations": for `G = S_N`, `k(G) = p(N)`).
* `sum_sq_dim`: `∑ dᵢ² = |G|`.
* `exists_dim_eq_one` / `exists_trivial_block`: the trivial representation is one of the blocks.
* `mednykh_formula`: for every `g : ℕ`,
  `#HomTuples G g = |G|^{2g-1} ∑ᵢ dᵢ^{2-2g}` (integer powers; an identity in `k`).
  `mednykh_formula_pos` / `mednykh_formula_normalised` are the forms with natural-number powers
  for `g ≥ 1`, the latter in the paper's normalisation `#Hom / |G|^g = |G|^{g-1} ∑ dᵢ^{2-2g}`.
* `frobenius_mednykh`: all of the above bundled over `ℂ`, as an existence statement.
* Special cases used in the paper, as statements about `G` alone:
  `card_homTuples_one` (`g = 1`: `|G| k(G)`),
  `card_homTuples_two_bounds` (`g = 2`: between `|G|³` and `|G|³ k(G)`), and for all `g ≥ 1`
  `card_homTuples_bounds`; `card_commuting_pairs_eq`, `card_genus_two_bounds` restate them on
  the types used in `Combinatorics/SurfaceGroupCount.lean`.
* `symmetric_group_formula`, `symmetric_group_torus`, `symmetric_group_genus_two`: the displayed
  formula of Sec. S6 and the two sentences following it, for `G = S_N` (`|G| = N!`).

## Proof

`τ(x) = x(1)` is `|G|⁻¹` times the trace of left multiplication by `x` on `k[G]`
(`trace_mulLeft_monoidAlgebra`); transported to `Π i, M_{dᵢ}(k)` this is
`|G|⁻¹ ∑ᵢ dᵢ tr(xᵢ)` (`card_mul_coeff_one`).  Expanding a matrix unit in the basis of group
elements gives the Schur orthogonality relations for matrix coefficients
(`schur_orthogonality`), whence `K = ∑_{a,b} ⁅a,b⁆` acts on block `i` as the scalar
`(|G|/dᵢ)²` (`map_commSum`).  The number of solutions is the coefficient of `1` in `K^g`
(`coeff_one_commSum_pow`), i.e. `|G|⁻¹ ∑ᵢ dᵢ · dᵢ (|G|/dᵢ)^{2g}`.

`n = k(G)` is obtained from the case `g = 1` of the formula and Mathlib's count of commuting
pairs (`card_comm_eq_card_conjClasses_mul_card`).

## Remark on faithfulness

The paper sums over irreducible representations `R` of `S_N`; here the sum is over the blocks of
a Wedderburn decomposition of the group algebra.  That every block is an (absolutely)
irreducible representation of dimension `dᵢ` and that distinct blocks are inequivalent is
recorded in `span_range_blockRep` (Burnside) and `character_orthogonality`; that there are as
many blocks as conjugacy classes is `num_blocks_eq_card_conjClasses`.  The classification of
*all* irreducible representations as the blocks (a standard consequence) is not formalized.
-/

open MonoidAlgebra
open scoped commutatorElement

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
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  · simp [Pi.single_eq_of_ne h, h]

omit [CharZero k] [Fintype ι] [DecidableEq ι] [∀ i, Nonempty (m i)] in
/-- **Burnside**: the matrices `ρᵢ(a)`, `a ∈ G`, span the full matrix algebra of block `i`;
in particular the block representations are (absolutely) irreducible. -/
theorem span_range_blockRep [DecidableEq ι] (i : ι) :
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

end ImpurityBound.Combinatorics.Mednykh

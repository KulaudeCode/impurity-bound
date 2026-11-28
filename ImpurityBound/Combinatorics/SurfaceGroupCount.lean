import Mathlib

/-!
# Counting homomorphisms from surface groups to a finite group (Sec. S6 of the paper)

This file formalizes the counting statements used in the symmetric-orbifold example of
"Bulk Entanglement Bounds Quantum Impurity Entropy from Below":

* main text, paragraph "Entropy loss in symmetric orbifolds" (before Eq. (21)):
  *"It remains to count these choices with the orbifold normalization.  At genus two their
  total weight is at most `N! p(N)`, where `p(N)` counts the partitions of `N`.  On the torus
  the commuting-pair condition leaves a total weight `p(N)`.  Thus the torus count has no
  factorial factor.  Using `p(N) ≤ 2^N` …"*
* Supplemental Material, Sec. S6: *"Here `φ : π₁(Σ_g) → S_N` specifies an unbranched degree-`N`
  cover …  On the sphere there is only the trivial cover …"* and, after the character formula
  `#Hom(π₁(Σ_g), S_N)/(N!)^g = (N!)^{g-1} ∑_R (dim R)^{2-2g}`,
  *"There are `p(N)` such representations, each of dimension at least one.  The torus gives
  `p(N)`.  At genus two the trivial representation alone contributes `N!`, and the total weight
  lies between `N!` and `N! p(N)`."*, and *"… and `p(N) ≤ 2^N` …"*.

The paper obtains these statements from the Frobenius–Mednykh character formula.  That formula
is *not* proved in this file; instead the consequences that the paper uses (genus `0`, `1`, `2`)
are proved **directly and unconditionally** (no representation theory), for an arbitrary finite
group `G`, and then specialised to `G = S_N = Equiv.Perm (Fin N)`:

* `card_commuting_pairs`: `#{(a,b) : ab = ba} = k(G) · |G|` (torus), `k(G)` the number of
  conjugacy classes;
* `card_genus_two_lower`, `card_genus_two_upper`:
  `|G|³ ≤ #{(a,b,c,d) : [a,b][c,d] = 1} ≤ |G|³ · k(G)` (genus two).  With
  `N(h) := #{(a,b) : [a,b] = h}` (`commCount`), the count is `∑_h N(h) N(h⁻¹) = ∑_h N(h)²`
  (`card_genus_two_eq`); the lower bound is Cauchy–Schwarz with `∑_h N(h) = |G|²`, the upper
  bound uses `N(h) ≤ N(1) = |G| k(G)` (`commCount_le_commCount_one`, `commCount_one`);
* `card_conjClasses_perm`: `k(S_N) = p(N)` (cycle types);
* `card_partition_le_two_pow`: `p(N) ≤ 2^N` (partitions inject into compositions; in fact
  `p(N) ≤ 2^(N-1)`, `card_partition_le_two_pow_pred`);
* `surfaceGroup g`: the standard presentation `⟨a₁,b₁,…,a_g,b_g | ∏ᵢ [aᵢ,bᵢ]⟩` of `π₁(Σ_g)`,
  and `homSurfaceEquiv`: `Hom(π₁(Σ_g), G) ≃ {(aᵢ,bᵢ)ᵢ : ∏ᵢ [aᵢ,bᵢ] = 1}`;
* `card_hom_sphere`, `card_hom_torus`, `card_hom_genus_two_lower/upper`: the resulting counts of
  homomorphisms for `g = 0, 1, 2`;
* `torus_weight`, `genus_two_weight_bounds`: the summary in the paper's normalisation,
  `#Hom(π₁(T²), S_N)/N! = p(N)` and
  `N! ≤ #Hom(π₁(Σ₂), S_N)/(N!)² ≤ N! · p(N) ≤ N! · 2^N`.

Conventions.  `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹` is Mathlib's group commutator; its notation is a
scoped instance, so users of this file need `open scoped commutatorElement`.  `p(N)` is
`Fintype.card (Nat.Partition N)`.  The number of homomorphisms is expressed with `Nat.card`
(a `Fintype` instance on `surfaceGroup g →* G` is also provided, so that
`Nat.card_eq_fintype_card` applies and finite sums over homomorphisms make sense).
-/

namespace ImpurityBound.Combinatorics

open Finset
open scoped commutatorElement

/-! ### Commuting pairs and the genus-two count for a finite group -/

section Counting

variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- **Torus count.**  The number of commuting pairs in a finite group `G` is `k(G) · |G|`, where
`k(G)` is the number of conjugacy classes (Burnside's lemma for the conjugation action). -/
theorem card_commuting_pairs :
    Fintype.card {p : G × G // p.1 * p.2 = p.2 * p.1}
      = Fintype.card (ConjClasses G) * Fintype.card G := by
  simp only [← Nat.card_eq_fintype_card]
  exact card_comm_eq_card_conjClasses_mul_card G

/-- `commCount G h` is the number `N(h)` of pairs `(a, b) ∈ G × G` with commutator
`⁅a, b⁆ = h`. -/
def commCount (h : G) : ℕ := #{p : G × G | ⁅p.1, p.2⁆ = h}

/-- `∑_h N(h) = |G|²`: every pair has exactly one commutator. -/
theorem sum_commCount : ∑ h, commCount G h = Fintype.card G ^ 2 := by
  unfold commCount
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : G × G => ⁅p.1, p.2⁆) (s := univ)
    (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
  simp [sq]

/-- `N(h⁻¹) = N(h)`, because `⁅b, a⁆ = ⁅a, b⁆⁻¹`. -/
theorem commCount_inv (h : G) : commCount G h⁻¹ = commCount G h := by
  unfold commCount
  refine Finset.card_equiv (Equiv.prodComm G G) ?_
  intro p
  simp only [mem_filter, mem_univ, true_and, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [← commutatorElement_inv p.1 p.2, inv_eq_iff_eq_inv]

/-- `N(1) = k(G) · |G|`: pairs with trivial commutator are commuting pairs. -/
theorem commCount_one : commCount G 1 = Fintype.card (ConjClasses G) * Fintype.card G := by
  rw [← card_commuting_pairs, Fintype.card_subtype]
  unfold commCount
  congr 1
  ext p
  simp [commutatorElement_eq_one_iff_mul_comm]

/-- `N(h) ≤ N(1)`.  For fixed `b`, the set `{a : a b a⁻¹ = h b}` is empty or a coset of the
centraliser `{a : a b a⁻¹ = b}` of `b`. -/
theorem commCount_le_commCount_one (h : G) : commCount G h ≤ commCount G 1 := by
  unfold commCount
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.card_filter, ← Finset.card_filter]
  rcases (univ.filter fun a : G => ⁅a, b⁆ = h).eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
  · rw [he]; simp
  · refine Finset.card_le_card_of_injOn (fun a => a₀⁻¹ * a) ?_
      (fun a _ a' _ haa' => mul_left_cancel haa')
    intro a ha
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ha ha₀ ⊢
    rw [commutatorElement_eq_one_iff_mul_comm]
    have h1 : a * b * a⁻¹ = a₀ * b * a₀⁻¹ := by
      have h2 := ha.trans ha₀.symm
      rw [commutatorElement_def, commutatorElement_def] at h2
      exact mul_right_cancel h2
    calc a₀⁻¹ * a * b = a₀⁻¹ * (a * b * a⁻¹) * a := by group
      _ = a₀⁻¹ * (a₀ * b * a₀⁻¹) * a := by rw [h1]
      _ = b * (a₀⁻¹ * a) := by group

/-- The genus-two count is `∑_h N(h) N(h⁻¹) = ∑_h N(h)²`. -/
theorem card_genus_two_eq :
    Fintype.card {q : G × G × G × G // ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1}
      = ∑ h, commCount G h ^ 2 := by
  calc Fintype.card {q : G × G × G × G // ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1}
      = Fintype.card {r : (G × G) × (G × G) // ⁅r.1.1, r.1.2⁆ * ⁅r.2.1, r.2.2⁆ = 1} :=
        (Fintype.card_congr ((Equiv.prodAssoc G G (G × G)).subtypeEquiv (fun q => by simp))).symm
    _ = ∑ p : G × G, commCount G ⁅p.1, p.2⁆⁻¹ := by
        rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold commCount
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun p' _ => ?_
        simp only [mul_eq_one_iff_eq_inv']
    _ = ∑ p : G × G, commCount G ⁅p.1, p.2⁆ := by simp only [commCount_inv]
    _ = ∑ h, ∑ p : G × G with ⁅p.1, p.2⁆ = h, commCount G ⁅p.1, p.2⁆ :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ h, commCount G h ^ 2 := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2]), Finset.sum_const,
          smul_eq_mul, sq]
        rfl

/-- **Genus two, lower bound**: `|G|³ ≤ #{(a,b,c,d) : [a,b][c,d] = 1}`.
(Cauchy–Schwarz: `|G|⁴ = (∑_h N(h))² ≤ |G| ∑_h N(h)²`.)  In the character formula this is the
contribution of the trivial representation. -/
theorem card_genus_two_lower :
    Fintype.card G ^ 3
      ≤ Fintype.card {q : G × G × G × G // ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1} := by
  rw [card_genus_two_eq]
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset G)) (f := commCount G)
  rw [sum_commCount, card_univ] at h
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have h' : Fintype.card G * Fintype.card G ^ 3
      ≤ Fintype.card G * ∑ g, commCount G g ^ 2 := by
    calc Fintype.card G * Fintype.card G ^ 3 = (Fintype.card G ^ 2) ^ 2 := by ring
      _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_left h' hpos

/-- **Genus two, upper bound**: `#{(a,b,c,d) : [a,b][c,d] = 1} ≤ |G|³ · k(G)`.
(`∑_h N(h)² ≤ N(1) ∑_h N(h) = |G| k(G) · |G|²`.) -/
theorem card_genus_two_upper :
    Fintype.card {q : G × G × G × G // ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1}
      ≤ Fintype.card G ^ 3 * Fintype.card (ConjClasses G) := by
  rw [card_genus_two_eq]
  calc ∑ h, commCount G h ^ 2 ≤ ∑ h, commCount G h * commCount G 1 :=
        Finset.sum_le_sum fun h _ => by
          rw [sq]; exact Nat.mul_le_mul_left _ (commCount_le_commCount_one G h)
    _ = (∑ h, commCount G h) * commCount G 1 := (Finset.sum_mul ..).symm
    _ = Fintype.card G ^ 3 * Fintype.card (ConjClasses G) := by
        rw [sum_commCount, commCount_one]; ring

end Counting

/-! ### Conjugacy classes of the symmetric group and partitions -/

section Partitions

/-- Conjugacy classes of `Perm α` are in bijection with partitions of `|α|` (cycle type, with
fixed points counted as parts of size one). -/
theorem card_conjClasses_perm_fintype (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (ConjClasses (Equiv.Perm α))
      = Fintype.card (Nat.Partition (Fintype.card α)) := by
  let f : ConjClasses (Equiv.Perm α) → Nat.Partition (Fintype.card α) :=
    Quotient.lift (fun σ => σ.partition) (fun σ τ h => Equiv.Perm.partition_eq_of_isConj.mp h)
  have hf : ∀ σ : Equiv.Perm α, f (ConjClasses.mk σ) = σ.partition := fun σ => rfl
  refine Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective x
    obtain ⟨τ, rfl⟩ := ConjClasses.mk_surjective y
    rw [hf, hf] at hxy
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (Equiv.Perm.partition_eq_of_isConj.mpr hxy)
  · intro p
    -- the parts `≥ 2` are realised as a cycle type; the remaining parts are all equal to `1`
    set m : Multiset ℕ := p.parts.filter (fun n => 2 ≤ n) with hm
    set k : ℕ := Multiset.card (p.parts.filter (fun n => ¬ 2 ≤ n)) with hk
    have h1 : p.parts.filter (fun n => ¬ 2 ≤ n) = Multiset.replicate k 1 := by
      rw [Multiset.eq_replicate]
      refine ⟨rfl, fun b hb => ?_⟩
      rw [Multiset.mem_filter] at hb
      have := p.parts_pos hb.1
      omega
    have h2 : p.parts = m + Multiset.replicate k 1 := by
      rw [← h1]; exact (Multiset.filter_add_not _ _).symm
    have h3 : m.sum + k = Fintype.card α := by
      have := p.parts_sum
      rw [h2, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
      exact this
    obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff α (m := m)).mpr
      ⟨by omega, fun a ha => (Multiset.mem_filter.mp ha).2⟩
    refine ⟨ConjClasses.mk g, ?_⟩
    rw [hf]
    apply Nat.Partition.ext
    rw [Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType, hg, h2]
    congr 2
    omega

/-- **Conjugacy classes of `S_N` ↔ partitions of `N`**: `k(S_N) = p(N)`.  (In the paper this
enters as "there are `p(N)` irreducible representations of `S_N`"; the identification of the
number of irreducible representations with `k(G)` is not needed for the direct counts below.) -/
theorem card_conjClasses_perm (N : ℕ) :
    Fintype.card (ConjClasses (Equiv.Perm (Fin N))) = Fintype.card (Nat.Partition N) := by
  rw [card_conjClasses_perm_fintype, Fintype.card_fin]

/-- `p(N) ≤ 2^(N-1)`: listing the parts of a partition gives an injection into the compositions
of `N`, of which there are `2^(N-1)`. -/
theorem card_partition_le_two_pow_pred (N : ℕ) :
    Fintype.card (Nat.Partition N) ≤ 2 ^ (N - 1) := by
  classical
  let f : Nat.Partition N → Composition N := fun p =>
    ⟨p.parts.toList, fun {i} hi => p.parts_pos (Multiset.mem_toList.mp hi), by
      rw [Multiset.sum_toList]; exact p.parts_sum⟩
  have hf : Function.Injective f := by
    intro p q h
    have h' : p.parts.toList = q.parts.toList := congrArg Composition.blocks h
    apply Nat.Partition.ext
    rw [← Multiset.coe_toList p.parts, h', Multiset.coe_toList]
  calc Fintype.card (Nat.Partition N) ≤ Fintype.card (Composition N) :=
        Fintype.card_le_of_injective f hf
    _ = 2 ^ (N - 1) := composition_card N

/-- **`p(N) ≤ 2^N`**, the bound on the partition number used for Eq. (21) of the paper. -/
theorem card_partition_le_two_pow (N : ℕ) : Fintype.card (Nat.Partition N) ≤ 2 ^ N :=
  (card_partition_le_two_pow_pred N).trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le N 1))

end Partitions

/-! ### The surface group and its homomorphisms -/

section SurfaceGroup

/-- The standard surface relator `∏_{i<g} [aᵢ, bᵢ]` in the free group on the `2g` generators
`aᵢ = of (inl i)`, `bᵢ = of (inr i)`. -/
def surfaceRelator (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  (List.ofFn fun i : Fin g =>
    ⁅FreeGroup.of (Sum.inl i : Fin g ⊕ Fin g), FreeGroup.of (Sum.inr i : Fin g ⊕ Fin g)⁆).prod

/-- The fundamental group `π₁(Σ_g)` of the closed orientable surface of genus `g`, in its
standard presentation `⟨a₁, b₁, …, a_g, b_g | [a₁,b₁] ⋯ [a_g,b_g]⟩`. -/
def surfaceGroup (g : ℕ) : Type := PresentedGroup {surfaceRelator g}

instance (g : ℕ) : Group (surfaceGroup g) :=
  inferInstanceAs (Group (PresentedGroup {surfaceRelator g}))

namespace surfaceGroup

/-- The generator `aᵢ` of the surface group. -/
def a {g : ℕ} (i : Fin g) : surfaceGroup g :=
  (PresentedGroup.of (Sum.inl i) : PresentedGroup {surfaceRelator g})

/-- The generator `bᵢ` of the surface group. -/
def b {g : ℕ} (i : Fin g) : surfaceGroup g :=
  (PresentedGroup.of (Sum.inr i) : PresentedGroup {surfaceRelator g})

end surfaceGroup

/-- A homomorphism out of the free group maps the surface relator to the product of the
commutators of the images of the generators. -/
theorem map_surfaceRelator {H : Type*} [Group H] (g : ℕ) (ψ : FreeGroup (Fin g ⊕ Fin g) →* H) :
    ψ (surfaceRelator g) = (List.ofFn fun i : Fin g =>
      ⁅ψ (FreeGroup.of (Sum.inl i)), ψ (FreeGroup.of (Sum.inr i))⁆).prod := by
  unfold surfaceRelator
  rw [map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp

/-- The defining relation `[a₁,b₁] ⋯ [a_g,b_g] = 1` of the surface group. -/
theorem surfaceGroup.relation (g : ℕ) :
    (List.ofFn fun i : Fin g => ⁅surfaceGroup.a i, surfaceGroup.b i⁆).prod = 1 := by
  have h : (PresentedGroup.mk {surfaceRelator g}) (surfaceRelator g) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  rw [map_surfaceRelator] at h
  exact h

variable (G : Type*) [Group G]

/-- **Universal property of the surface group**: homomorphisms `π₁(Σ_g) → G` are the same as
tuples `(aᵢ, bᵢ)_{i<g}` of elements of `G` with `[a₁,b₁] ⋯ [a_g,b_g] = 1`; the homomorphism `φ`
corresponds to `i ↦ (φ aᵢ, φ bᵢ)`. -/
def homSurfaceEquiv (g : ℕ) :
    (surfaceGroup g →* G) ≃
      {f : Fin g → G × G // (List.ofFn fun i => ⁅(f i).1, (f i).2⁆).prod = 1} where
  toFun φ := ⟨fun i => (φ (surfaceGroup.a i), φ (surfaceGroup.b i)), by
    have h := congrArg φ (surfaceGroup.relation g)
    rw [map_list_prod, List.map_ofFn, map_one] at h
    rw [← h]
    congr 2
    funext i
    simp⟩
  invFun f := PresentedGroup.toGroup
    (f := Sum.elim (fun i => (f.1 i).1) (fun i => (f.1 i).2)) (by
      intro r hr
      rw [Set.mem_singleton_iff] at hr
      subst hr
      rw [map_surfaceRelator]
      simpa using f.2)
  left_inv φ := by
    apply PresentedGroup.ext
    rintro (i | i) <;> exact (PresentedGroup.toGroup.of _).trans rfl
  right_inv f := by
    ext i <;> exact (PresentedGroup.toGroup.of _).trans rfl

@[simp]
theorem homSurfaceEquiv_apply (g : ℕ) (φ : surfaceGroup g →* G) (i : Fin g) :
    (homSurfaceEquiv G g φ).1 i = (φ (surfaceGroup.a i), φ (surfaceGroup.b i)) := rfl

@[simp]
theorem homSurfaceEquiv_symm_apply_a (g : ℕ)
    (f : {f : Fin g → G × G // (List.ofFn fun i => ⁅(f i).1, (f i).2⁆).prod = 1}) (i : Fin g) :
    (homSurfaceEquiv G g).symm f (surfaceGroup.a i) = (f.1 i).1 :=
  congrArg (fun x => (x.1 i).1) ((homSurfaceEquiv G g).apply_symm_apply f)

@[simp]
theorem homSurfaceEquiv_symm_apply_b (g : ℕ)
    (f : {f : Fin g → G × G // (List.ofFn fun i => ⁅(f i).1, (f i).2⁆).prod = 1}) (i : Fin g) :
    (homSurfaceEquiv G g).symm f (surfaceGroup.b i) = (f.1 i).2 :=
  congrArg (fun x => (x.1 i).2) ((homSurfaceEquiv G g).apply_symm_apply f)

/-- There are finitely many homomorphisms from a surface group to a finite group. -/
instance instFiniteHomSurfaceGroup [Finite G] (g : ℕ) : Finite (surfaceGroup g →* G) :=
  Finite.of_injective (fun φ => ((homSurfaceEquiv G g) φ).1)
    (fun _ _ h => (homSurfaceEquiv G g).injective (Subtype.ext h))

/-- The finite type of homomorphisms from a surface group to a finite group (transported along
`homSurfaceEquiv`). -/
noncomputable instance instFintypeHomSurfaceGroup [Fintype G] [DecidableEq G] (g : ℕ) :
    Fintype (surfaceGroup g →* G) :=
  Fintype.ofEquiv _ (homSurfaceEquiv G g).symm

/-- `#Hom(π₁(Σ_g), G) = #{(aᵢ,bᵢ)_{i<g} : ∏ᵢ [aᵢ,bᵢ] = 1}`. -/
theorem card_hom_surfaceGroup [Fintype G] [DecidableEq G] (g : ℕ) :
    Nat.card (surfaceGroup g →* G)
      = Fintype.card {f : Fin g → G × G // (List.ofFn fun i => ⁅(f i).1, (f i).2⁆).prod = 1} := by
  rw [Nat.card_congr (homSurfaceEquiv G g), Nat.card_eq_fintype_card]

/-- Sanity check of the presentation: `π₁(S²)` is trivial. -/
instance : Subsingleton (surfaceGroup 0) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective {surfaceRelator 0} x
  obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective {surfaceRelator 0} y
  rw [Subsingleton.elim x y]

/-- Sanity check of the presentation: `π₁(T²)` is abelian. -/
theorem surfaceGroup_one_comm (x y : surfaceGroup 1) : x * y = y * x := by
  have hab : Commute (surfaceGroup.a (0 : Fin 1)) (surfaceGroup.b 0) := by
    have h := surfaceGroup.relation 1
    simpa [commutatorElement_eq_one_iff_commute] using h
  have hgen : ∀ z : PresentedGroup {surfaceRelator 1}, z ∈ Subgroup.closure
      (Set.range (PresentedGroup.of : Fin 1 ⊕ Fin 1 → PresentedGroup {surfaceRelator 1})) := by
    intro z
    rw [PresentedGroup.closure_range_of]
    exact Subgroup.mem_top z
  have hcomm : (Set.range
      (PresentedGroup.of : Fin 1 ⊕ Fin 1 → PresentedGroup {surfaceRelator 1})).Pairwise
        Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    rcases i with i | i <;> rcases j with j | j <;>
      obtain rfl := Fin.fin_one_eq_zero i <;> obtain rfl := Fin.fin_one_eq_zero j
    · exact Commute.refl _
    · exact hab
    · exact hab.symm
    · exact Commute.refl _
  have key : ∀ x y : PresentedGroup {surfaceRelator 1}, x * y = y * x := fun x y => by
    have := Subgroup.isMulCommutative_closure hcomm
    exact setLike_mul_comm (hgen x) (hgen y)
  exact key x y

end SurfaceGroup

/-! ### Counting homomorphisms from surface groups of genus `0`, `1`, `2` -/

section HomCount

/-- **Sphere**: there is only the trivial homomorphism `π₁(S²) → G` ("on the sphere there is only
the trivial cover"). -/
theorem card_hom_sphere (G : Type*) [Group G] : Nat.card (surfaceGroup 0 →* G) = 1 := by
  rw [Nat.card_congr (homSurfaceEquiv G 0), Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩, ⟨⟨fun i => i.elim0, by simp⟩⟩⟩

variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- The genus-one tuples of `homSurfaceEquiv` are the commuting pairs. -/
theorem card_surfaceTuples_one :
    Fintype.card {f : Fin 1 → G × G // (List.ofFn fun i => ⁅(f i).1, (f i).2⁆).prod = 1}
      = Fintype.card {p : G × G // p.1 * p.2 = p.2 * p.1} :=
  Fintype.card_congr ((Equiv.funUnique (Fin 1) (G × G)).subtypeEquiv fun f => by
    simp [commutatorElement_eq_one_iff_mul_comm])

/-- The genus-two tuples of `homSurfaceEquiv` are the quadruples `(a,b,c,d)` with
`[a,b][c,d] = 1`. -/
theorem card_surfaceTuples_two :
    Fintype.card {f : Fin 2 → G × G // (List.ofFn fun i => ⁅(f i).1, (f i).2⁆).prod = 1}
      = Fintype.card {q : G × G × G × G // ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1} :=
  Fintype.card_congr (((finTwoArrowEquiv (G × G)).trans
    (Equiv.prodAssoc G G (G × G))).subtypeEquiv fun f => by simp)

/-- **Torus**: `#Hom(π₁(T²), G) = k(G) · |G|`. -/
theorem card_hom_torus :
    Nat.card (surfaceGroup 1 →* G) = Fintype.card (ConjClasses G) * Fintype.card G := by
  rw [card_hom_surfaceGroup, card_surfaceTuples_one, card_commuting_pairs]

/-- `#Hom(π₁(Σ₂), G) = #{(a,b,c,d) : [a,b][c,d] = 1}`. -/
theorem card_hom_genus_two :
    Nat.card (surfaceGroup 2 →* G)
      = Fintype.card {q : G × G × G × G // ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1} := by
  rw [card_hom_surfaceGroup, card_surfaceTuples_two]

/-- **Genus two, lower bound**: `|G|³ ≤ #Hom(π₁(Σ₂), G)`. -/
theorem card_hom_genus_two_lower : Fintype.card G ^ 3 ≤ Nat.card (surfaceGroup 2 →* G) := by
  rw [card_hom_genus_two]; exact card_genus_two_lower G

/-- **Genus two, upper bound**: `#Hom(π₁(Σ₂), G) ≤ |G|³ · k(G)`. -/
theorem card_hom_genus_two_upper :
    Nat.card (surfaceGroup 2 →* G) ≤ Fintype.card G ^ 3 * Fintype.card (ConjClasses G) := by
  rw [card_hom_genus_two]; exact card_genus_two_upper G

end HomCount

/-! ### Summary for the symmetric group, in the paper's normalisation -/

section Summary

/-- `#Hom(π₁(T²), S_N) = p(N) · N!`. -/
theorem card_hom_torus_perm (N : ℕ) :
    Nat.card (surfaceGroup 1 →* Equiv.Perm (Fin N))
      = Fintype.card (Nat.Partition N) * N.factorial := by
  rw [card_hom_torus, card_conjClasses_perm, Fintype.card_perm, Fintype.card_fin]

/-- `(N!)³ ≤ #Hom(π₁(Σ₂), S_N)`. -/
theorem card_hom_genus_two_perm_lower (N : ℕ) :
    N.factorial ^ 3 ≤ Nat.card (surfaceGroup 2 →* Equiv.Perm (Fin N)) := by
  have h := card_hom_genus_two_lower (Equiv.Perm (Fin N))
  rwa [Fintype.card_perm, Fintype.card_fin] at h

/-- `#Hom(π₁(Σ₂), S_N) ≤ (N!)³ · p(N)`. -/
theorem card_hom_genus_two_perm_upper (N : ℕ) :
    Nat.card (surfaceGroup 2 →* Equiv.Perm (Fin N))
      ≤ N.factorial ^ 3 * Fintype.card (Nat.Partition N) := by
  have h := card_hom_genus_two_upper (Equiv.Perm (Fin N))
  rwa [Fintype.card_perm, Fintype.card_fin, card_conjClasses_perm] at h

/-- **Torus weight** (paper: "On the torus the commuting-pair condition leaves a total weight
`p(N)`"; Sec. S6: "The torus gives `p(N)`"):
`#Hom(π₁(T²), S_N) / N! = p(N)`. -/
theorem torus_weight (N : ℕ) :
    (Nat.card (surfaceGroup 1 →* Equiv.Perm (Fin N)) : ℝ) / (N.factorial : ℝ)
      = (Fintype.card (Nat.Partition N) : ℝ) := by
  have hN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  rw [card_hom_torus_perm]
  push_cast
  field_simp

/-- **Genus-two weight** (paper: "At genus two their total weight is at most `N! p(N)`";
Sec. S6: "At genus two the trivial representation alone contributes `N!`, and the total weight
lies between `N!` and `N! p(N)`", together with `p(N) ≤ 2^N`):
`N! ≤ #Hom(π₁(Σ₂), S_N) / (N!)² ≤ N! · p(N) ≤ N! · 2^N`. -/
theorem genus_two_weight_bounds (N : ℕ) :
    (N.factorial : ℝ)
        ≤ (Nat.card (surfaceGroup 2 →* Equiv.Perm (Fin N)) : ℝ) / (N.factorial : ℝ) ^ 2 ∧
      (Nat.card (surfaceGroup 2 →* Equiv.Perm (Fin N)) : ℝ) / (N.factorial : ℝ) ^ 2
        ≤ (N.factorial : ℝ) * (Fintype.card (Nat.Partition N) : ℝ) ∧
      (N.factorial : ℝ) * (Fintype.card (Nat.Partition N) : ℝ) ≤ (N.factorial : ℝ) * 2 ^ N := by
  have hN : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr N.factorial_pos
  have hl : (N.factorial : ℝ) ^ 3
      ≤ (Nat.card (surfaceGroup 2 →* Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast card_hom_genus_two_perm_lower N
  have hu : (Nat.card (surfaceGroup 2 →* Equiv.Perm (Fin N)) : ℝ)
      ≤ (N.factorial : ℝ) ^ 3 * (Fintype.card (Nat.Partition N) : ℝ) := by
    exact_mod_cast card_hom_genus_two_perm_upper N
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    calc (N.factorial : ℝ) * (N.factorial : ℝ) ^ 2 = (N.factorial : ℝ) ^ 3 := by ring
      _ ≤ _ := hl
  · rw [div_le_iff₀ (by positivity)]
    calc (Nat.card (surfaceGroup 2 →* Equiv.Perm (Fin N)) : ℝ)
        ≤ (N.factorial : ℝ) ^ 3 * (Fintype.card (Nat.Partition N) : ℝ) := hu
      _ = _ := by ring
  · have h2 : (Fintype.card (Nat.Partition N) : ℝ) ≤ 2 ^ N := by
      exact_mod_cast card_partition_le_two_pow N
    exact mul_le_mul_of_nonneg_left h2 hN.le

end Summary

end ImpurityBound.Combinatorics

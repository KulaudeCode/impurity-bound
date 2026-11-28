import Mathlib

/-!
# Permutation singlets of the symmetric orbifold: Eq. (S8)

This file formalizes the combinatorial content of the last paragraph of Sec. S6 ("Entropy loss
and Rényi mutual information in the symmetric orbifold") of the paper
*Bulk Entanglement Bounds Quantum Impurity Entropy from Below*:

> With the trivial representation at both ends, the strip trace projects onto permutation
> singlets [15].  Let `Z_h(L, β)` be the partition function of one Ising strip with this field at
> both ends, and `ρ` its normalized Gibbs state.  In the trace with permutation `σ`, each cycle
> `C` contributes `Tr ρ^{|C|}` after division by `Z_h(L, β)^N`.  The identity contributes one,
> while each nonidentity term is at most `Tr ρ²`.  Thus
>
> `1 ≤ N! Z_orb,h(L, β) / Z_h(L, β)^N ≤ 1 + (N! - 1) Z_h(L, 2β) / Z_h(L, β)²`.      (S8)

## Setting

The single-copy strip Hamiltonian has a discrete spectrum `E_j`, `j : κ`.  Everything is expressed
through the Boltzmann weights `w j = e^{-β E_j} ≥ 0`, a summable family `w : κ → ℝ`, so that

* `Z_h(L, β) = ∑' j, w j`,
* `Z_h(L, kβ) = ∑' j, w j ^ k` (in particular `Z_h(L, 2β) = ∑' j, w j ^ 2`),
* `Tr ρ^k = (∑' j, w j ^ k) / (∑' j, w j) ^ k`.

The unnormalized Gibbs operator of `N` copies is the `N`-fold tensor power of the diagonal
operator `diag w`; in the product basis `e_{i 0} ⊗ ⋯ ⊗ e_{i (N-1)}`, `i : Fin N → κ`, it is diagonal
with entries `∏ k, w (i k)`, and a permutation `σ` of the copies permutes the basis vectors.  Hence
`Tr (σ · (diag w)^{⊗N})` is the sum of `∏ k, w (i k)` over the index tuples fixed by `σ`; this is
the definition `permTrace` (for a finite index set it is literally a matrix trace, see
`permTrace_eq_trace`).  The projector onto permutation singlets is `(1/N!) ∑_σ σ`, which gives the
definition `orbifoldSum` of `Z_orb,h(L, β)`; for a finite index set it is the trace over the
symmetric subspace, i.e. the sum over multisets of `N` levels (`orbifoldSum_eq_sym`, Burnside).

The identification of the orbifold strip partition function with this singlet projection is the
physical input quoted from Ref. [15] (input P11 of the blueprint); it is not derived here.  Neither
is the decay of `Z_h(L, 2β)/Z_h(L, β)²` as `L → ∞` (bulk free energy of the Ising strip): it appears
only as the hypothesis of `tendsto_singlet_ratio` and `tendsto_log_orbifoldSum`.

## Main definitions and statements

* `ImpurityBound.Orbifold.permTrace` : `Tr (σ · (diag w)^{⊗N})`.
* `ImpurityBound.Orbifold.permTrace_eq_prod_cycles` : cycle factorisation
  `Tr (σ ρ^{⊗N}) = ∏_{cycles C} Tr ρ^{|C|}`, in terms of `Equiv.Perm.cycleType` (which lists the
  cycles of length `≥ 2`) and of the `N - σ.cycleType.sum` fixed points.
* `ImpurityBound.Orbifold.permTrace_div_pow_eq_prod_cycles` : the same after division by
  `Z^N`, i.e. "each cycle `C` contributes `Tr ρ^{|C|}`" with the normalized `ρ`.
* `ImpurityBound.Orbifold.permTrace_one`, `ImpurityBound.Orbifold.permTrace_div_le_of_ne_one` :
  "The identity contributes one, while each nonidentity term is at most `Tr ρ²`."
* `ImpurityBound.Orbifold.orbifoldSum` : `Z_orb = (1/N!) ∑_σ Tr (σ · (diag w)^{⊗N})`.
* `ImpurityBound.Orbifold.singlet_bounds` : Eq. (S8).
* `ImpurityBound.Orbifold.orbifoldSum_eq_sym` : Burnside's lemma, `Z_orb = ∑_{multisets}`.
* `ImpurityBound.Orbifold.tendsto_singlet_ratio`, `ImpurityBound.Orbifold.tendsto_log_orbifoldSum` :
  consequence of (S8) used in "Taking `L → ∞` at fixed `N` and `β` gives
  `z_orb,h(β) = z_h(β)^N / √N!`": if `Z(2β)/Z(β)² → 0` then `N! Z_orb / Z^N → 1`, i.e.
  `log Z_orb - (N log Z - log N!) → 0`.

## Proof sketch

A tuple `i : Fin N → κ` is fixed by `σ` iff it is constant on the cycles of `σ`, so the fixed
tuples are the functions on the set of cycles (`invariantEquiv`), fixed points counting as cycles
of length one.  The sum over all functions of a product over cycles factorises
(`hasSum_pi_prod`, Fubini for nonnegative summable families), a cycle of length `m` giving
`∑' j, w j ^ m`.  For (S8): a nonidentity `σ` has a cycle of length `k ≥ 2`, and
`∑ w^k ≤ Z^{k-2} ∑ w²`, `∑ w^m ≤ Z^m` for the remaining cycles.

No statement of the paper is weakened.  All statements about infinite sums assume `0 ≤ w j` and
`Summable w` (true for Boltzmann weights with a finite Gibbs trace); (S8) in addition needs
`0 < ∑' j, w j` in order to divide.
-/

open scoped BigOperators
open Equiv Equiv.Perm

namespace ImpurityBound.Orbifold

variable {κ : Type*}

/-! ### A finite product of sums is the sum over all tuples of the products -/

/-- Auxiliary: `hasSum_pi_prod` for the index type `Fin n`. -/
theorem hasSum_pi_prod_fin (n : ℕ) : ∀ (g : Fin n → κ → ℝ),
    (∀ i j, 0 ≤ g i j) → (∀ i, Summable (g i)) →
    HasSum (fun f : Fin n → κ => ∏ i, g i (f i)) (∏ i, ∑' j, g i j) := by
  induction n with
  | zero =>
    intro g _ _
    simp
  | succ n ih =>
    intro g hg hs
    have ih := ih (fun i => g i.succ) (fun i j => hg _ j) (fun i => hs _)
    set G : (Fin n → κ) → ℝ := fun f => ∏ i, g (Fin.succ i) (f i) with hG
    have hG0 : 0 ≤ G := fun f => Finset.prod_nonneg fun i _ => hg _ _
    have hg0 : 0 ≤ g 0 := fun j => hg 0 j
    have hsum : Summable (fun x : κ × (Fin n → κ) => g 0 x.1 * G x.2) :=
      Summable.mul_of_nonneg (f := g 0) (g := G) (hs 0) ih.summable hg0 hG0
    have key := HasSum.mul (f := g 0) (g := G) (hs 0).hasSum ih hsum
    rw [Fin.prod_univ_succ]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => κ)).hasSum_iff]
    convert key using 2 with x
    simp [Fin.prod_univ_succ, hG]

/-- Distributivity of a finite product over (infinite) sums of nonnegative terms:
`∑_{f : ι → κ} ∏_i g i (f i) = ∏_i ∑_j g i j`. -/
theorem hasSum_pi_prod {ι : Type*} [Fintype ι] (g : ι → κ → ℝ)
    (hg : ∀ i j, 0 ≤ g i j) (hs : ∀ i, Summable (g i)) :
    HasSum (fun f : ι → κ => ∏ i, g i (f i)) (∏ i, ∑' j, g i j) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h := hasSum_pi_prod_fin (Fintype.card ι) (fun k => g (e.symm k)) (fun k j => hg _ j)
    (fun k => hs _)
  rw [Equiv.prod_comp e.symm (fun i => ∑' j, g i j)] at h
  rw [← (e.arrowCongr (Equiv.refl κ)).symm.hasSum_iff]
  convert h using 2 with f
  simp only [Function.comp_apply]
  rw [← Equiv.prod_comp e.symm]
  simp

/-! ### Power sums of a nonnegative summable family -/

section PowerSums

variable {w : κ → ℝ}

/-- `∑ w^m` converges for `m ≥ 1` (i.e. `Z(mβ) < ∞`). -/
theorem summable_pow_of_nonneg (hw : ∀ j, 0 ≤ w j) (hs : Summable w) {m : ℕ}
    (hm : 1 ≤ m) : Summable (fun j => w j ^ m) := by
  refine Summable.of_nonneg_of_le (fun j => pow_nonneg (hw j) m) (fun j => ?_)
    (hs.mul_left ((∑' j, w j) ^ (m - 1)))
  have hle : w j ≤ ∑' j, w j := hs.le_tsum j (fun j' _ => hw j')
  calc w j ^ m = w j ^ (m - 1) * w j := by rw [← pow_succ, Nat.sub_add_cancel hm]
    _ ≤ (∑' j, w j) ^ (m - 1) * w j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw j) hle _) (hw j)

/-- `∑ w^m ≤ (∑ w)^{m-a} ∑ w^a` for `1 ≤ a ≤ m` (each `w j ≤ ∑ w`). -/
theorem tsum_pow_le_mul (hw : ∀ j, 0 ≤ w j) (hs : Summable w) {a m : ℕ} (ha : 1 ≤ a)
    (ham : a ≤ m) : ∑' j, w j ^ m ≤ (∑' j, w j) ^ (m - a) * ∑' j, w j ^ a := by
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j => ?_) (summable_pow_of_nonneg hw hs (ha.trans ham))
    ((summable_pow_of_nonneg hw hs ha).mul_left _)
  have hle : w j ≤ ∑' j, w j := hs.le_tsum j (fun j' _ => hw j')
  calc w j ^ m = w j ^ (m - a) * w j ^ a := by rw [← pow_add, Nat.sub_add_cancel ham]
    _ ≤ (∑' j, w j) ^ (m - a) * w j ^ a :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw j) hle _) (pow_nonneg (hw j) _)

/-- `∑ w^m ≤ (∑ w)^m` for `m ≥ 1`, i.e. `Tr ρ^m ≤ 1`. -/
theorem tsum_pow_le_pow (hw : ∀ j, 0 ≤ w j) (hs : Summable w) {m : ℕ} (hm : 1 ≤ m) :
    ∑' j, w j ^ m ≤ (∑' j, w j) ^ m := by
  have := tsum_pow_le_mul hw hs le_rfl hm
  simp only [pow_one] at this
  rwa [← pow_succ, Nat.sub_add_cancel hm] at this

theorem prod_map_tsum_pow_nonneg (hw : ∀ j, 0 ≤ w j) (t : Multiset ℕ) :
    0 ≤ (t.map (fun k => ∑' j, w j ^ k)).prod := by
  refine Multiset.prod_nonneg fun x hx => ?_
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hx
  exact tsum_nonneg fun j => pow_nonneg (hw j) k

theorem prod_map_tsum_pow_le (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (t : Multiset ℕ)
    (ht : ∀ k ∈ t, 1 ≤ k) :
    (t.map (fun k => ∑' j, w j ^ k)).prod ≤ (∑' j, w j) ^ t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add]
    have h1 : ∑' j, w j ^ a ≤ (∑' j, w j) ^ a :=
      tsum_pow_le_pow hw hs (ht a (Multiset.mem_cons_self a t))
    have h2 := ih (fun k hk => ht k (Multiset.mem_cons_of_mem hk))
    exact mul_le_mul h1 h2 (prod_map_tsum_pow_nonneg hw t) (pow_nonneg (tsum_nonneg hw) _)

end PowerSums

/-! ### Tuples fixed by a permutation are functions on its set of cycles -/

section CycleDecomposition

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Index set of the cycles of `σ`: the nontrivial cycles (`Equiv.Perm.cycleFactorsFinset`)
together with the fixed points, counted as cycles of length one. -/
abbrev CycleIndex (σ : Perm α) : Type _ := σ.cycleFactorsFinset ⊕ {x : α // σ x = x}

/-- The cycle of `σ` through a point. -/
def cycleProj (σ : Perm α) (x : α) : CycleIndex σ :=
  if h : σ x = x then Sum.inr ⟨x, h⟩
  else Sum.inl ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩

theorem cycleProj_of_fixed (σ : Perm α) {x : α} (h : σ x = x) :
    cycleProj σ x = Sum.inr ⟨x, h⟩ := by
  simp [cycleProj, h]

theorem cycleProj_of_not_fixed (σ : Perm α) {x : α} (h : σ x ≠ x) :
    cycleProj σ x = Sum.inl ⟨σ.cycleOf x,
      cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩ := by
  simp [cycleProj, h]

theorem cycleProj_apply (σ : Perm α) (x : α) : cycleProj σ (σ x) = cycleProj σ x := by
  by_cases h : σ x = x
  · simp [h]
  · have h' : σ (σ x) ≠ σ x := by simpa using h
    rw [cycleProj_of_not_fixed σ h, cycleProj_of_not_fixed σ h']
    simp [cycleOf_self_apply]

/-- The points lying on a nontrivial cycle `c` of `σ` are the points of the support of `c`. -/
theorem cycleProj_eq_inl_iff (σ : Perm α) (c : σ.cycleFactorsFinset) (x : α) :
    cycleProj σ x = Sum.inl c ↔ x ∈ c.1.support := by
  constructor
  · intro h
    by_cases hx : σ x = x
    · rw [cycleProj_of_fixed σ hx] at h
      cases h
    · rw [cycleProj_of_not_fixed σ hx] at h
      have h2 : σ.cycleOf x = c.1 := congrArg Subtype.val (Sum.inl.inj h)
      exact (eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c.1 c.2 x).mp h2.symm
  · intro h
    have hx : σ x ≠ x := mem_support.mp (mem_cycleFactorsFinset_support_le c.2 h)
    rw [cycleProj_of_not_fixed σ hx]
    congr 1
    exact Subtype.ext (cycle_is_cycleOf h c.2).symm

theorem cycleProj_eq_inr_iff (σ : Perm α) (p : {x : α // σ x = x}) (x : α) :
    cycleProj σ x = Sum.inr p ↔ x = p.1 := by
  constructor
  · intro h
    by_cases hx : σ x = x
    · rw [cycleProj_of_fixed σ hx] at h
      exact congrArg Subtype.val (Sum.inr.inj h)
    · rw [cycleProj_of_not_fixed σ hx] at h
      cases h
  · rintro rfl
    exact cycleProj_of_fixed σ p.2

theorem cycleProj_surjective (σ : Perm α) : Function.Surjective (cycleProj σ) := by
  rintro (c | p)
  · obtain ⟨x, hx⟩ := IsCycle.nonempty_support (mem_cycleFactorsFinset_iff.mp c.2).1
    exact ⟨x, (cycleProj_eq_inl_iff σ c x).mpr hx⟩
  · exact ⟨p.1, (cycleProj_eq_inr_iff σ p p.1).mpr rfl⟩

/-- The number of fixed points of `σ`. -/
theorem card_fixed (σ : Perm α) :
    Fintype.card {x : α // σ x = x} = Fintype.card α - σ.cycleType.sum := by
  rw [sum_cycleType, ← Finset.card_compl, Fintype.card_subtype]
  congr 1
  ext x
  simp

omit [Fintype α] [DecidableEq α] in
theorem apply_zpow_eq_of_invariant {i : α → κ} {σ : Perm α} (h : ∀ k, i (σ k) = i k)
    (n : ℤ) (k : α) : i ((σ ^ n) k) = i k := by
  have hnat : ∀ (τ : Perm α), (∀ k, i (τ k) = i k) → ∀ (m : ℕ) (k : α), i ((τ ^ m) k) = i k := by
    intro τ hτ m
    induction m with
    | zero => intro k; simp
    | succ m ih => intro k; rw [pow_succ, Perm.mul_apply, ih, hτ]
  have hinv : ∀ k, i (σ⁻¹ k) = i k := fun k => by
    have := h (σ⁻¹ k)
    simpa using this.symm
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact hnat σ h m k
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hnat σ⁻¹ hinv m k

/-- A tuple fixed by `σ` is constant on the cycles of `σ`. -/
theorem eq_of_cycleProj_eq {i : α → κ} {σ : Perm α} (h : ∀ k, i (σ k) = i k) {x y : α}
    (hxy : cycleProj σ x = cycleProj σ y) : i x = i y := by
  by_cases hx : σ x = x
  · have h1 : cycleProj σ x = Sum.inr ⟨x, hx⟩ := (cycleProj_eq_inr_iff σ ⟨x, hx⟩ x).mpr rfl
    rw [hxy] at h1
    have := (cycleProj_eq_inr_iff σ ⟨x, hx⟩ y).mp h1
    rw [this]
  · have hmem : σ.cycleOf x ∈ σ.cycleFactorsFinset :=
      cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)
    have h1 : cycleProj σ x = Sum.inl ⟨σ.cycleOf x, hmem⟩ := cycleProj_of_not_fixed σ hx
    rw [hxy] at h1
    have h2 := (cycleProj_eq_inl_iff σ ⟨σ.cycleOf x, hmem⟩ y).mp h1
    obtain ⟨n, hn⟩ := (mem_support_cycleOf_iff.mp h2).1
    rw [← hn, apply_zpow_eq_of_invariant h]

/-- Tuples invariant under `σ` are the same thing as functions on the set of cycles of `σ`. -/
noncomputable def invariantEquiv (κ : Type*) (σ : Perm α) :
    {i : α → κ // ∀ k, i (σ k) = i k} ≃ (CycleIndex σ → κ) where
  toFun i q := i.1 (Function.surjInv (cycleProj_surjective σ) q)
  invFun f := ⟨fun x => f (cycleProj σ x), fun k => congrArg f (cycleProj_apply σ k)⟩
  left_inv i := by
    apply Subtype.ext
    funext x
    exact eq_of_cycleProj_eq i.2 (Function.surjInv_eq (cycleProj_surjective σ) _)
  right_inv f := by
    funext q
    simp [Function.surjInv_eq]

/-- Cycle factorisation for a permutation of an arbitrary finite set `α`: the sum over the
`σ`-invariant tuples `i : α → κ` of `∏ k, w (i k)` is the product over the cycles of `σ` of the
power sums `∑' j, w j ^ |C|`; the fixed points contribute `(∑' j, w j) ^ (#α - σ.cycleType.sum)`. -/
theorem tsum_invariant_eq {w : κ → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (σ : Perm α) :
    ∑' i : {i : α → κ // ∀ k, i (σ k) = i k}, ∏ k, w (i.1 k)
      = (σ.cycleType.map (fun k => ∑' j, w j ^ k)).prod
        * (∑' j, w j) ^ (Fintype.card α - σ.cycleType.sum) := by
  rw [← card_fixed σ, ← (invariantEquiv κ σ).symm.tsum_eq]
  have h1 : ∀ f : CycleIndex σ → κ, ∏ k, w (((invariantEquiv κ σ).symm f).1 k)
      = ∏ q, w (f q) ^ (Finset.univ.filter (fun x => cycleProj σ x = q)).card := by
    intro f
    have := Finset.prod_fiberwise' Finset.univ (cycleProj σ) (fun q => w (f q))
    rw [show (∏ k, w (((invariantEquiv κ σ).symm f).1 k)) = ∏ k, w (f (cycleProj σ k)) from rfl,
      ← this]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [Finset.prod_const]
  simp_rw [h1]
  have hcard : ∀ q : CycleIndex σ,
      1 ≤ (Finset.univ.filter (fun x => cycleProj σ x = q)).card := by
    intro q
    obtain ⟨x, hx⟩ := cycleProj_surjective σ q
    exact Finset.card_pos.mpr ⟨x, by simp [hx]⟩
  have h2 := hasSum_pi_prod
    (fun (q : CycleIndex σ) j => w j ^ (Finset.univ.filter (fun x => cycleProj σ x = q)).card)
    (fun q j => pow_nonneg (hw j) _) (fun q => summable_pow_of_nonneg hw hs (hcard q))
  rw [h2.tsum_eq, Fintype.prod_sum_type]
  congr 1
  · have : ∀ c : σ.cycleFactorsFinset,
        Finset.univ.filter (fun x => cycleProj σ x = Sum.inl c) = c.1.support := by
      intro c
      ext x
      simp [cycleProj_eq_inl_iff]
    simp_rw [this]
    rw [cycleType_def, Multiset.map_map]
    exact Finset.prod_coe_sort σ.cycleFactorsFinset (fun c => ∑' j, w j ^ c.support.card)
  · have : ∀ p : {x : α // σ x = x},
        Finset.univ.filter (fun x => cycleProj σ x = Sum.inr p) = {p.1} := by
      intro p
      ext x
      simp [cycleProj_eq_inr_iff]
    simp_rw [this]
    simp

end CycleDecomposition

/-! ### The trace with a permutation and Eq. (S8) -/

section Singlet

variable {w : κ → ℝ}

/-- Trace of the permutation `σ` on the `N`-fold tensor power of the diagonal operator `w`
(`Tr (σ · (diag w)^{⊗N})`): the sum of `∏ k, w (i k)` over the index tuples `i` fixed by `σ`.
With `w j = e^{-β E_j}` this is the trace of `σ e^{-β H}` over `N` copies of the strip. -/
noncomputable def permTrace (w : κ → ℝ) {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑' i : {i : Fin N → κ // ∀ k, i (σ k) = i k}, ∏ k, w (i.1 k)

/-- **Cycle factorisation** `Tr (σ ρ^{⊗N}) = ∏_{cycles C} Tr ρ^{|C|}` (Sec. S6: "In the trace
with permutation `σ`, each cycle `C` contributes `Tr ρ^{|C|}`"), for the unnormalized weights:
`σ.cycleType` is the multiset of the lengths of the cycles of length `≥ 2`, each contributing
`∑' j, w j ^ k = Z(kβ)`, and each of the `N - σ.cycleType.sum` fixed points is a cycle of length
one contributing `∑' j, w j = Z(β)`. -/
theorem permTrace_eq_prod_cycles (hw : ∀ j, 0 ≤ w j) (hs : Summable w) {N : ℕ}
    (σ : Equiv.Perm (Fin N)) :
    permTrace w σ = (σ.cycleType.map (fun k => ∑' j, w j ^ k)).prod
      * (∑' j, w j) ^ (N - σ.cycleType.sum) := by
  rw [permTrace, tsum_invariant_eq hw hs σ, Fintype.card_fin]

/-- The cycle factorisation in the paper's normalisation: after division by `Z^N`, each cycle
of length `k ≥ 2` contributes `Tr ρ^k = Z(kβ)/Z(β)^k`, and the fixed points contribute one. -/
theorem permTrace_div_pow_eq_prod_cycles (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (hZ : 0 < ∑' j, w j) {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permTrace w σ / (∑' j, w j) ^ N
      = (σ.cycleType.map (fun k => (∑' j, w j ^ k) / (∑' j, w j) ^ k)).prod := by
  have key : ∀ t : Multiset ℕ,
      (t.map (fun k => (∑' j, w j ^ k) / (∑' j, w j) ^ k)).prod
        = (t.map (fun k => ∑' j, w j ^ k)).prod / (∑' j, w j) ^ t.sum := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.prod_cons,
        Multiset.sum_cons, pow_add, div_mul_div_comm]
  have hsum : σ.cycleType.sum ≤ N := by simpa using sum_cycleType_le σ
  have hpow : (∑' j, w j) ^ N
      = (∑' j, w j) ^ σ.cycleType.sum * (∑' j, w j) ^ (N - σ.cycleType.sum) := by
    rw [← pow_add, Nat.add_sub_cancel' hsum]
  rw [key, permTrace_eq_prod_cycles hw hs, hpow,
    mul_div_mul_right _ _ (pow_pos hZ (N - σ.cycleType.sum)).ne']

theorem permTrace_nonneg (hw : ∀ j, 0 ≤ w j) {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    0 ≤ permTrace w σ :=
  tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => hw _

/-- "The identity contributes one" (after division by `Z^N`): `Tr (diag w)^{⊗N} = Z^N`. -/
theorem permTrace_one (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (N : ℕ) :
    permTrace w (1 : Equiv.Perm (Fin N)) = (∑' j, w j) ^ N := by
  rw [permTrace_eq_prod_cycles hw hs]
  simp

/-- A nonidentity permutation (which exists only for `N ≥ 2`) has a cycle of length `k ≥ 2`,
so its trace is at most `Z(2β) Z(β)^{N-2}`. -/
theorem permTrace_le_of_ne_one (hw : ∀ j, 0 ≤ w j) (hs : Summable w) {N : ℕ}
    {σ : Equiv.Perm (Fin N)} (hσ : σ ≠ 1) :
    2 ≤ N ∧ permTrace w σ ≤ (∑' j, w j ^ 2) * (∑' j, w j) ^ (N - 2) := by
  have hne : σ.cycleType ≠ 0 := fun h => hσ (cycleType_eq_zero.mp h)
  obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hk
  have hk2 : 2 ≤ k := two_le_of_mem_cycleType hk
  have hsum : k + t.sum ≤ N := by
    have := sum_cycleType_le σ
    rwa [ht, Multiset.sum_cons, Fintype.card_fin] at this
  refine ⟨by omega, ?_⟩
  rw [permTrace_eq_prod_cycles hw hs, ht, Multiset.map_cons, Multiset.prod_cons,
    Multiset.sum_cons]
  have hZ1 : 0 ≤ ∑' j, w j := tsum_nonneg hw
  have h1 : ∑' j, w j ^ k ≤ (∑' j, w j) ^ (k - 2) * ∑' j, w j ^ 2 :=
    tsum_pow_le_mul hw hs (by norm_num) hk2
  have h2 : (t.map (fun k => ∑' j, w j ^ k)).prod ≤ (∑' j, w j) ^ t.sum :=
    prod_map_tsum_pow_le hw hs t fun m hm =>
      le_trans (by norm_num) (two_le_of_mem_cycleType (ht ▸ Multiset.mem_cons_of_mem hm))
  have h3 := prod_map_tsum_pow_nonneg hw t
  have hexp : N - 2 = (k - 2) + t.sum + (N - (k + t.sum)) := by omega
  calc (∑' j, w j ^ k) * (t.map (fun k => ∑' j, w j ^ k)).prod * (∑' j, w j) ^ (N - (k + t.sum))
      ≤ ((∑' j, w j) ^ (k - 2) * ∑' j, w j ^ 2) * (∑' j, w j) ^ t.sum
          * (∑' j, w j) ^ (N - (k + t.sum)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h3
          (mul_nonneg (pow_nonneg hZ1 _) (tsum_nonneg fun j => pow_nonneg (hw j) 2)))
          (pow_nonneg hZ1 _)
    _ = (∑' j, w j ^ 2) * (∑' j, w j) ^ (N - 2) := by
        rw [hexp, pow_add, pow_add]; ring

/-- "each nonidentity term is at most `Tr ρ²`": for `σ ≠ 1`,
`Tr (σ ρ^{⊗N}) ≤ Tr ρ² = Z(2β)/Z(β)²` for the normalized Gibbs state `ρ`. -/
theorem permTrace_div_le_of_ne_one (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (hZ : 0 < ∑' j, w j) {N : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : σ ≠ 1) :
    permTrace w σ / (∑' j, w j) ^ N ≤ (∑' j, w j ^ 2) / (∑' j, w j) ^ 2 := by
  obtain ⟨hN, hle⟩ := permTrace_le_of_ne_one hw hs hσ
  rw [div_le_div_iff₀ (pow_pos hZ N) (pow_pos hZ 2)]
  calc permTrace w σ * (∑' j, w j) ^ 2
      ≤ (∑' j, w j ^ 2) * (∑' j, w j) ^ (N - 2) * (∑' j, w j) ^ 2 :=
        mul_le_mul_of_nonneg_right hle (pow_nonneg hZ.le 2)
    _ = (∑' j, w j ^ 2) * (∑' j, w j) ^ N := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hN]

/-- Projection onto permutation singlets: the orbifold partition sum
`Z_orb = Tr (P_sym · (diag w)^{⊗N})` with `P_sym = (1/N!) ∑_σ σ`. -/
noncomputable def orbifoldSum (w : κ → ℝ) (N : ℕ) : ℝ :=
  (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), permTrace w σ

theorem factorial_mul_orbifoldSum (w : κ → ℝ) (N : ℕ) :
    (N.factorial : ℝ) * orbifoldSum w N = ∑ σ : Equiv.Perm (Fin N), permTrace w σ := by
  unfold orbifoldSum
  rw [mul_inv_cancel_left₀]
  exact_mod_cast N.factorial_ne_zero

/-- **Eq. (S8)** of the paper:
`1 ≤ N! Z_orb,h(L,β) / Z_h(L,β)^N ≤ 1 + (N! - 1) Z_h(L,2β) / Z_h(L,β)²`,
with `w j = e^{-β E_j}`, `Z_h(L,β) = ∑' j, w j`, `Z_h(L,2β) = ∑' j, w j ^ 2` and
`Z_orb,h = orbifoldSum w N`.  The identity permutation contributes one, the other terms are
nonnegative and each of the `N! - 1` of them is at most `Tr ρ² = Z(2β)/Z(β)²`. -/
theorem singlet_bounds (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (hZ : 0 < ∑' j, w j) (N : ℕ) :
    1 ≤ N.factorial * orbifoldSum w N / (∑' j, w j) ^ N ∧
    N.factorial * orbifoldSum w N / (∑' j, w j) ^ N
      ≤ 1 + (N.factorial - 1) * ((∑' j, w j ^ 2) / (∑' j, w j) ^ 2) := by
  rw [factorial_mul_orbifoldSum]
  have hZN : 0 < (∑' j, w j) ^ N := pow_pos hZ N
  have hsplit : ∑ σ : Equiv.Perm (Fin N), permTrace w σ
      = (∑' j, w j) ^ N + ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), permTrace w σ := by
    rw [← permTrace_one hw hs N, Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  constructor
  · rw [one_le_div hZN, hsplit]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun σ _ => permTrace_nonneg hw σ)
  · rw [hsplit, add_div, div_self hZN.ne', Finset.sum_div]
    have hcard : ((Finset.univ.erase (1 : Equiv.Perm (Fin N))).card : ℝ) = N.factorial - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, Nat.cast_sub (Nat.factorial_pos N)]
      simp
    have hterm : ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), permTrace w σ / (∑' j, w j) ^ N
        ≤ ∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), (∑' j, w j ^ 2) / (∑' j, w j) ^ 2 :=
      Finset.sum_le_sum fun σ hσ =>
        permTrace_div_le_of_ne_one hw hs hZ (Finset.ne_of_mem_erase hσ)
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hterm
    linarith

/-- The lower bound of (S8) without division: `Z^N ≤ N! Z_orb`. -/
theorem pow_le_factorial_mul_orbifoldSum (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (N : ℕ) :
    (∑' j, w j) ^ N ≤ N.factorial * orbifoldSum w N := by
  rw [factorial_mul_orbifoldSum, ← permTrace_one hw hs N]
  exact Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin N) => permTrace w σ)
    (fun σ _ => permTrace_nonneg hw σ) (Finset.mem_univ 1)

theorem orbifoldSum_pos (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (hZ : 0 < ∑' j, w j) (N : ℕ) :
    0 < orbifoldSum w N := by
  have h := pow_le_factorial_mul_orbifoldSum hw hs N
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  exact (mul_pos_iff_of_pos_left hfac).mp (lt_of_lt_of_le (pow_pos hZ N) h)

/-- Consequence of (S8) used for "Taking `L → ∞` at fixed `N` and `β`": along any family of
spectra for which `Z(2β)/Z(β)² → 0`, the ratio `N! Z_orb / Z^N` tends to one. -/
theorem tendsto_singlet_ratio {ι : Type*} {l : Filter ι} {w : ι → κ → ℝ}
    (hw : ∀ a j, 0 ≤ w a j) (hs : ∀ a, Summable (w a)) (hZ : ∀ a, 0 < ∑' j, w a j)
    (h : Filter.Tendsto (fun a => (∑' j, w a j ^ 2) / (∑' j, w a j) ^ 2) l (nhds 0)) (N : ℕ) :
    Filter.Tendsto (fun a => N.factorial * orbifoldSum (w a) N / (∑' j, w a j) ^ N) l
      (nhds 1) := by
  have hub : Filter.Tendsto (fun a => 1 + ((N.factorial : ℝ) - 1)
      * ((∑' j, w a j ^ 2) / (∑' j, w a j) ^ 2)) l (nhds 1) := by
    simpa using (h.const_mul ((N.factorial : ℝ) - 1)).const_add 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
    (fun a => (singlet_bounds (hw a) (hs a) (hZ a) N).1)
    (fun a => (singlet_bounds (hw a) (hs a) (hZ a) N).2)

/-- Logarithmic form of `tendsto_singlet_ratio`:
`log Z_orb - (N log Z - log N!) → 0`, i.e. asymptotically `Z_orb = Z^N / N!`
(whence `z_orb,h(β) = z_h(β)^N / √N!` for the boundary factors, the strip having two ends). -/
theorem tendsto_log_orbifoldSum {ι : Type*} {l : Filter ι} {w : ι → κ → ℝ}
    (hw : ∀ a j, 0 ≤ w a j) (hs : ∀ a, Summable (w a)) (hZ : ∀ a, 0 < ∑' j, w a j)
    (h : Filter.Tendsto (fun a => (∑' j, w a j ^ 2) / (∑' j, w a j) ^ 2) l (nhds 0)) (N : ℕ) :
    Filter.Tendsto (fun a => Real.log (orbifoldSum (w a) N)
      - (N * Real.log (∑' j, w a j) - Real.log N.factorial)) l (nhds 0) := by
  have h1 := (tendsto_singlet_ratio hw hs hZ h N).log one_ne_zero
  rw [Real.log_one] at h1
  refine h1.congr fun a => ?_
  have hfac : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have horb : orbifoldSum (w a) N ≠ 0 := (orbifoldSum_pos (hw a) (hs a) (hZ a) N).ne'
  rw [Real.log_div (mul_ne_zero hfac horb) (pow_pos (hZ a) N).ne', Real.log_mul hfac horb,
    Real.log_pow]
  ring

end Singlet

/-! ### Burnside: the singlet projection is the trace over the symmetric subspace -/

section Burnside

variable {N : ℕ}

/-- The multiset of entries of a tuple of levels. -/
def tupleSym (i : Fin N → κ) : Sym κ N := ⟨Finset.univ.val.map i, by simp⟩

/-- For a finite index set, `permTrace` is a finite sum over all tuples. -/
theorem permTrace_eq_sum [Fintype κ] [DecidableEq κ] (w : κ → ℝ) (σ : Equiv.Perm (Fin N)) :
    permTrace w σ = ∑ i : Fin N → κ, if (∀ k, i (σ k) = i k) then ∏ k, w (i k) else 0 := by
  rw [permTrace, tsum_fintype, ← Finset.sum_filter]
  exact (Finset.sum_subtype (p := fun i : Fin N → κ => ∀ k, i (σ k) = i k)
    (Finset.univ.filter (fun i : Fin N → κ => ∀ k, i (σ k) = i k))
    (by simp) (fun i => ∏ k, w (i k))).symm

/-- Sanity check of the definition `permTrace` for a finite index set: it is the matrix trace of
the permutation matrix of the action `i ↦ i ∘ σ⁻¹` of `σ` on the product basis, times the `N`-fold
tensor (Kronecker) power of `diag w`, which in the product basis is the diagonal matrix with
entries `∏ k, w (i k)`. -/
theorem permTrace_eq_trace [Fintype κ] [DecidableEq κ] (w : κ → ℝ) (σ : Equiv.Perm (Fin N)) :
    permTrace w σ = Matrix.trace
      (Equiv.Perm.permMatrix ℝ (Equiv.arrowCongr σ (Equiv.refl κ))
        * Matrix.diagonal (fun i : Fin N → κ => ∏ k, w (i k))) := by
  rw [permTrace_eq_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : (i ∘ σ.symm = i) ↔ ∀ k, i (σ k) = i k := by
    constructor
    · intro h k
      have := congrFun h (σ k)
      simpa using this.symm
    · intro h
      funext k
      have := h (σ.symm k)
      simpa using this.symm
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, ite_mul,
    one_mul, zero_mul]
  refine if_congr ?_ rfl rfl
  have harr : (Equiv.arrowCongr σ (Equiv.refl κ)) i = i ∘ σ.symm := rfl
  rw [harr, hiff]

theorem prod_eq_tupleSym (w : κ → ℝ) (i : Fin N → κ) :
    ∏ k, w (i k) = ((tupleSym i).1.map w).prod := by
  show ∏ k, w (i k) = ((Finset.univ.val.map i).map w).prod
  rw [Multiset.map_map]
  rfl

theorem tupleSym_comp_perm (i : Fin N → κ) (τ : Equiv.Perm (Fin N)) :
    tupleSym (i ∘ τ) = tupleSym i := by
  apply Subtype.ext
  show Finset.univ.val.map (i ∘ τ) = Finset.univ.val.map i
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Every multiset of `N` levels is the multiset of entries of some tuple. -/
theorem tupleSym_surjective : Function.Surjective (tupleSym : (Fin N → κ) → Sym κ N) := by
  intro s
  obtain ⟨l, hl⟩ := Quotient.exists_rep s.1
  have hlen : l.length = N := by
    have := s.2
    rw [← hl] at this
    simpa using this
  subst hlen
  refine ⟨l.get, Subtype.ext ?_⟩
  show Finset.univ.val.map l.get = s.1
  rw [Fin.univ_val_map, List.ofFn_get, ← hl]
  rfl

/-- Two tuples with the same multiset of entries differ by a permutation of the copies. -/
theorem exists_perm_of_tupleSym_eq [DecidableEq κ] {i i₀ : Fin N → κ}
    (h : tupleSym i = tupleSym i₀) : ∃ τ : Equiv.Perm (Fin N), i₀ ∘ τ = i := by
  have hm : Finset.univ.val.map i = Finset.univ.val.map i₀ := congrArg Subtype.val h
  have h1 : ∀ (f : Fin N → κ) (j : κ),
      Fintype.card {k // f k = j} = Multiset.count j (Finset.univ.val.map f) := by
    intro f j
    rw [Fintype.card_subtype, Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    refine Multiset.filter_congr fun x _ => eq_comm
  have hcard : ∀ j : κ, Fintype.card {k // i k = j} = Fintype.card {k // i₀ k = j} := by
    intro j
    rw [h1, h1, hm]
  let e : ∀ j, {k // i k = j} ≃ {k // i₀ k = j} := fun j => Fintype.equivOfCardEq (hcard j)
  exact ⟨Equiv.ofFiberEquiv e, funext fun k => Equiv.ofFiberEquiv_map e k⟩

/-- Orbit–stabilizer: summed over the tuples with a given multiset of entries, the orders of the
stabilizers add up to `N!`. -/
theorem sum_card_stabilizer [Fintype κ] [DecidableEq κ] (s : Sym κ N) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N → κ => tupleSym i = s),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ k, i (σ k) = i k)).card
      = N.factorial := by
  obtain ⟨i₀, rfl⟩ := tupleSym_surjective s
  have hstab : ∀ i ∈ Finset.univ.filter (fun i : Fin N → κ => tupleSym i = tupleSym i₀),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ k, i (σ k) = i k)).card
        = (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) => i₀ ∘ τ = i)).card := by
    intro i hi
    obtain ⟨τ₀, rfl⟩ := exists_perm_of_tupleSym_eq (Finset.mem_filter.mp hi).2
    refine Finset.card_bij (fun σ _ => τ₀ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      funext k
      simpa using hσ k
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      refine ⟨τ₀⁻¹ * τ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      intro k
      have := congrFun hτ k
      simpa using this
  rw [Finset.sum_congr rfl hstab,
    ← Finset.card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm (Fin N) => i₀ ∘ τ)
      (s := Finset.univ)]
  · simp [Fintype.card_perm]
  · intro τ _
    simp [tupleSym_comp_perm]

/-- **Burnside's lemma** for the singlet projection: for a finite index set `κ`, `orbifoldSum`
is the trace of `(diag w)^{⊗N}` over the symmetric subspace, i.e. the sum over multisets of `N`
levels of the product of their weights ("the strip trace projects onto permutation singlets"). -/
theorem orbifoldSum_eq_sym [Fintype κ] [DecidableEq κ] (w : κ → ℝ) (N : ℕ) :
    orbifoldSum w N = ∑ s : Sym κ N, (s.1.map w).prod := by
  have hN : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  unfold orbifoldSum
  rw [inv_mul_eq_iff_eq_mul₀ hN]
  simp_rw [permTrace_eq_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin N → κ,
      ∑ σ : Equiv.Perm (Fin N), (if (∀ k, i (σ k) = i k) then ∏ k, w (i k) else 0)
      = ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ k, i (σ k) = i k)).card : ℝ)
        * ((tupleSym i).1.map w).prod := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, prod_eq_tupleSym]
  simp_rw [h1]
  rw [← Finset.sum_fiberwise Finset.univ tupleSym, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), ← Finset.sum_mul,
    ← Nat.cast_sum, sum_card_stabilizer]

end Burnside

end ImpurityBound.Orbifold

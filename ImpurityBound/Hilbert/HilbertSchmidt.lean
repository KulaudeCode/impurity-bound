import Mathlib

/-!
# Hilbert–Schmidt norms of three-point amplitudes: the functional steps of Secs. S3 and S4

This file formalizes the Hilbert-space ("functional-analytic") steps in the derivation of
Eq. (14) of "Bulk Entanglement Bounds Quantum Impurity Entropy from Below",

> `log ‖P‖_HS ≤ I⁽³⁾(1/2)`.   "This bounds the amplitude for any three unit bulk states."

and of its use in Secs. S3 and S4 of the Supplemental Material.

## What is assumed and what is proved

The quantum-field-theoretic inputs are *hypotheses* of the theorems below and are never asserted:
the existence of the sewing amplitudes, the sewing relation
`W_new(V v₁, v₂, v₃) = κ W_old(v₁, v₂, v₃)` produced by one step of Koebe's iteration, the fact
that the exterior of a round disk prepares the vacuum bra, the convergence of the matrix elements
of the iterates (Koebe's theorem and the kernel convergence theorem), and the value
`‖W‖² = e^{2I⁽³⁾(1/2)}` of the squared norm in the original replica coordinates.
Every deduction that the paper makes from these inputs is proved here.

## Conventions

* A *three-point amplitude* is a bounded bilinear map `P : H₂ →L[ℂ] H₃ →L[ℂ] H₁` ("`P(v, w)` is
  the state on the outer circle when bulk states `v` and `w` are inserted in the holes"), or a
  bounded trilinear form `W : H₁ →L[ℂ] H₂ →L[ℂ] H₃ →L[ℂ] ℂ` (the exterior amplitude `W` of
  Sec. S3 on the three caps).
* "Sewing to the reflected half sums `|⟨i|P(|j⟩,|k⟩)|²` over orthonormal bases on the three
  circles, giving the squared Hilbert–Schmidt norm of `P`": the statement `‖P‖_HS² = S` is
  written out as
  `HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖⟪b₁ p.1, P (b₂ p.2.1) (b₃ p.2.2)⟫_ℂ‖ ^ 2) S`
  for Hilbert bases `b₁, b₂, b₃` of the three legs, and likewise, with summand
  `‖W (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)‖ ^ 2`, for `W`; no definition hides these sums.
  Independence of the bases is proved for trilinear forms: by `hasSum_hilbertSchmidt_basis_indep`
  the sum for `W` does not depend on the three bases.  For the sum written with `P` the file
  proves only independence of the basis `b₁` of the outgoing leg (`hasSum_matrixElem_iff`: the
  sum equals `∑_{j,k} ‖P (b₂ j) (b₃ k)‖²`); independence of `b₂`, `b₃` is not stated for `P`
  (it is not needed, every statement below carries its bases explicitly).
* Inner products follow Mathlib's convention: `⟪x, y⟫_ℂ` is conjugate-linear in `x`.

## Main statements

* `trilinear_le_hilbertSchmidt` : `|⟨ψ|P(v,w)⟩| ≤ ‖P‖_HS ‖ψ‖ ‖v‖ ‖w‖` — the sentence after
  Eq. (14), "This bounds the amplitude for any three unit bulk states", and (Sec. S3)
  "Finiteness of `‖P‖_HS` … bounds the last matrix element for unit `v`".
  `norm_apply_le_hilbertSchmidt` is the operator form `‖P(v,w)‖ ≤ ‖P‖_HS ‖v‖ ‖w‖`,
  `form_le_hilbertSchmidt` the version for trilinear forms, and
  `trilinear_le_exp_of_hilbertSchmidt` the version with `‖P‖_HS² ≤ e^{2I}`: Eq. (14) implies the
  bound `BulkCFT.P_bound` assumed in the main development.
  `one_le_hilbertSchmidt_of_vacuum` : the normalization `P(|0⟩,|0⟩) = |0⟩` forces `‖P‖_HS ≥ 1`.
* `sewing_scalar` : the display of Sec. S3.  If `W_new(V v₁, v₂, v₃) = κ W_old(v₁, v₂, v₃)`,
  `W_old` is normalized on three vacua and the exterior of the new round disk prepares the vacuum
  bra, then `κ = ⟨0|V|0⟩` and `|κ| ≤ 1`.
* `sewing_hilbertSchmidt` (and `sewing_hilbertSchmidt_leg₂`, `sewing_hilbertSchmidt_leg₃`) :
  `‖W_new‖² = |κ|² ‖W_old‖²` (unitary invariance of the Hilbert–Schmidt norm in one leg);
  `sewing_hilbertSchmidt_le` : all of the display, `‖W_new‖ = |⟨0|V|0⟩| ‖W_old‖ ≤ ‖W_old‖`.
* `SewingStep`, `sewing_iteration` : "Each step multiplies the norm by `|⟨0|V|0⟩| ≤ 1` …
  Iterating gives …": along a sequence of sewing steps, cycling through the three legs in any
  order, `‖W_n‖² = ‖W_0‖² ∏_{m<n} |⟨0|V_m|0⟩|² ≤ ‖W_0‖²`.  `exists_sewingStep` shows that the
  hypotheses of a sewing step are satisfiable for every unit vector `Ω` and unitary `V` with
  `⟨Ω|V|Ω⟩ ≠ 0` (so the statements are not vacuous, and `|κ| < 1` does occur).
* `hilbertSchmidt_le_of_tendsto` (`hilbertSchmidt_le_of_tendsto_atTop` for sequences) : lower
  semicontinuity, "Summing their squared moduli first over any finite set of states proves
  `‖P‖_HS ≤ ‖W‖`".
* `existsUnique_amplitude_of_summable`, `reflection_positivity_of_finite_energy` : "Finiteness of
  `‖P‖_HS` extends the form from finite-energy insertions to all bulk states by continuity": a
  square-summable array of matrix elements is the array of matrix elements of a unique bounded
  bilinear map `P`, and positivity of `⟨ψ|P(Θv, v)⟩` on finite-energy states `v` extends to all
  states.
* `hilbertSchmidt_le_of_sewing_iteration`, `trilinear_le_of_sewing_iteration`,
  `trilinear_le_exp_of_sewing_iteration`, `exists_amplitude_of_sewing_iteration` : the previous
  items combined — the whole functional content of the second paragraph of Sec. S3: Eq. (14) and
  the resulting trilinear bound for the limiting amplitude `P` in circular coordinates.
* `trilinear_bound_contract`, `contractLegs`, `contractLegs_bound`, `contractLegs_vacuum`,
  `hilbertSchmidt_contract` : Sec. S4, "shrinking each circular cap from `s` to `s_*` acts on that
  leg by `(s_*/s)^D`, a contraction that preserves the vacuum.  Thus the norm of the trilinear
  amplitude for these smaller disks is also bounded by `e^{I⁽³⁾(1/2)}`", and the main text, "This
  composes each leg with a radial contraction, so the sewing norm can only decrease."

## Implementation notes

* The auxiliary lemmas live in the namespace `ImpurityBound.HilbertSchmidt`.  The key one is
  `HilbertSchmidt.hasSum_leg_iff`: for bounded functionals `F a`,
  `∑_{a,i} |F a (bᵢ)|² = ∑ₐ ‖F a‖²`, which expresses one leg of a Hilbert–Schmidt sum without
  reference to a basis (Riesz representation and Parseval).  Unitary invariance, basis
  independence and monotonicity under contractions follow leg by leg.
* The lower-semicontinuity statement is proved for an arbitrary nontrivial filter and with the
  bound on finite partial sums required only eventually ("for sufficiently late iterates").
* `sewing_scalar` uses only the three displayed relations, so it is stated for arbitrary
  functions `W_old`, `W_new` and for possibly different spaces on the three legs; the statements
  about Hilbert–Schmidt sums need bounded trilinear forms.
* `trilinear_bound_contract` is stated for arbitrary maps `P`, `c₂`, `c₃` (only `c₁`, whose adjoint
  is taken, must be a bounded operator) and does not need `0 ≤ N`.
-/

open scoped InnerProductSpace
open Filter Topology

namespace ImpurityBound

namespace HilbertSchmidt

/-! ### Sums of nonnegative families over a product -/

/-- A nonnegative family on a product whose fibres sum to `g a`, with `g` summing to `S`, sums to
`S` (the converse of `HasSum.prod_fiberwise` for nonnegative real families). -/
theorem hasSum_prod_of_fiber {α β : Type*} {f : α × β → ℝ} (hf : ∀ p, 0 ≤ f p) {g : α → ℝ}
    {S : ℝ} (hfib : ∀ a, HasSum (fun b => f (a, b)) (g a)) (hg : HasSum g S) : HasSum f S := by
  have hsum : Summable f := by
    rw [summable_prod_of_nonneg hf]
    refine ⟨fun a => (hfib a).summable, ?_⟩
    have : (fun a => ∑' b, f (a, b)) = g := funext fun a => (hfib a).tsum_eq
    rw [this]
    exact hg.summable
  have h2 : HasSum g (∑' p, f p) := hsum.hasSum.prod_fiberwise hfib
  rw [← h2.unique hg]
  exact hsum.hasSum

/-- Reindexing a real series along an equivalence. -/
theorem hasSum_reindex {α β : Type*} (e : α ≃ β) {f : β → ℝ} {g : α → ℝ}
    (h : ∀ a, g a = f (e a)) {S : ℝ} : HasSum g S ↔ HasSum f S := by
  rw [← e.hasSum_iff]
  have : g = f ∘ e := funext h
  rw [this]

/-- Reindexing a convergent real series along an equivalence. -/
theorem hasSum_of_reindex {α β : Type*} (e : α ≃ β) {f : β → ℝ} {S : ℝ} (hf : HasSum f S)
    {g : α → ℝ} (h : ∀ a, g a = f (e a)) : HasSum g S :=
  (hasSum_reindex e h).mpr hf

/-- The reindexing `((i, k), j) ↦ (i, j, k)` that makes the middle leg the inner summation. -/
def middleEquiv (α β γ : Type*) : (α × γ) × β ≃ α × β × γ where
  toFun r := (r.1.1, r.2, r.1.2)
  invFun p := ((p.1, p.2.2), p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

section

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Parseval and the Riesz representation -/

/-- Parseval's identity in a Hilbert basis: `∑ᵢ |⟨bᵢ|x⟩|² = ‖x‖²`. -/
theorem hasSum_norm_sq_coeff (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by simp) (b.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using h

/-- The image of a Hilbert basis under a unitary is a Hilbert basis. -/
noncomputable def mapBasis (b : HilbertBasis ι ℂ H) (U : H ≃ₗᵢ[ℂ] H) : HilbertBasis ι ℂ H :=
  HilbertBasis.ofRepr (U.symm.trans b.repr)

@[simp]
theorem mapBasis_apply (b : HilbertBasis ι ℂ H) (U : H ≃ₗᵢ[ℂ] H) (i : ι) :
    mapBasis b U i = U (b i) := rfl

/-- If `g ∘ V = κ f` for a unitary `V`, then `‖g‖ = |κ| ‖f‖`. -/
theorem norm_functional_of_comp_unitary (V : H ≃ₗᵢ[ℂ] H) (κ : ℂ) (f g : H →L[ℂ] ℂ)
    (h : ∀ x, g (V x) = κ * f x) : ‖g‖ = ‖κ‖ * ‖f‖ := by
  have h1 : g ∘L (V : H →L[ℂ] H) = κ • f := by
    ext x
    simpa using h x
  rw [← norm_smul, ← h1]
  exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv g V).symm

/-- Composing a bounded functional with a contraction does not increase its norm. -/
theorem norm_comp_le_of_contraction (f : H →L[ℂ] ℂ) (c : H →L[ℂ] H) (hc : ∀ x, ‖c x‖ ≤ ‖x‖) :
    ‖f ∘L c‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc x) (norm_nonneg _))

/-- The bounded functional `w ↦ ⟨x|T w⟩`. -/
noncomputable def braComp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E)
    (T : H →L[ℂ] E) : H →L[ℂ] ℂ :=
  (innerSL ℂ x) ∘L T

@[simp]
theorem braComp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E)
    (T : H →L[ℂ] E) (w : H) : braComp x T w = ⟪x, T w⟫_ℂ := rfl

variable [CompleteSpace H]

/-- For a bounded linear functional `f` on a Hilbert space and any Hilbert basis `b`,
`∑ᵢ |f(bᵢ)|² = ‖f‖²` (Riesz representation and Parseval).  In particular the left-hand side does
not depend on the basis. -/
theorem hasSum_norm_sq_functional (b : HilbertBasis ι ℂ H) (f : H →L[ℂ] ℂ) :
    HasSum (fun i => ‖f (b i)‖ ^ 2) (‖f‖ ^ 2) := by
  have h := hasSum_norm_sq_coeff b ((InnerProductSpace.toDual ℂ H).symm f)
  have e : ∀ i, ‖⟪b i, (InnerProductSpace.toDual ℂ H).symm f⟫_ℂ‖ = ‖f (b i)‖ := fun i => by
    rw [norm_inner_symm, InnerProductSpace.toDual_symm_apply]
  simpa only [e, LinearIsometryEquiv.norm_map] using h

/-- **One leg of a Hilbert–Schmidt sum, basis-free.**  For a family `F a` of bounded functionals
on a Hilbert space with Hilbert basis `b`,  `∑_{a,i} |F a (bᵢ)|² = ∑ₐ ‖F a‖²`. -/
theorem hasSum_leg_iff {α : Type*} (b : HilbertBasis ι ℂ H) (F : α → H →L[ℂ] ℂ) {S : ℝ} :
    HasSum (fun p : α × ι => ‖F p.1 (b p.2)‖ ^ 2) S ↔ HasSum (fun a => ‖F a‖ ^ 2) S := by
  constructor
  · intro h
    exact h.prod_fiberwise fun a => hasSum_norm_sq_functional b (F a)
  · intro h
    exact hasSum_prod_of_fiber (fun p => sq_nonneg _)
      (fun a => hasSum_norm_sq_functional b (F a)) h

/-- Monotonicity of one leg of a Hilbert–Schmidt sum: if `‖G a‖ ≤ ‖F a‖` for all `a`, then the
sum for `G` exists and is at most the sum for `F`. -/
theorem exists_hasSum_leg_le {α : Type*} (b : HilbertBasis ι ℂ H) (F G : α → H →L[ℂ] ℂ)
    (hGF : ∀ a, ‖G a‖ ≤ ‖F a‖) {S : ℝ}
    (hS : HasSum (fun p : α × ι => ‖F p.1 (b p.2)‖ ^ 2) S) :
    ∃ S', S' ≤ S ∧ HasSum (fun p : α × ι => ‖G p.1 (b p.2)‖ ^ 2) S' := by
  rw [hasSum_leg_iff] at hS
  have hle : ∀ a, ‖G a‖ ^ 2 ≤ ‖F a‖ ^ 2 := fun a =>
    pow_le_pow_left₀ (norm_nonneg _) (hGF a) 2
  have hsum : Summable fun a => ‖G a‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun a => sq_nonneg _) hle hS.summable
  exact ⟨∑' a, ‖G a‖ ^ 2, hasSum_le hle hsum.hasSum hS, (hasSum_leg_iff b G).mpr hsum.hasSum⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A bounded operator from a Hilbert space to a normed space whose columns in a Hilbert basis
are square-summable is bounded by the square root of the sum: the operator norm is at most the
Hilbert–Schmidt norm.  (Proof: by Hahn–Banach choose a norming functional `φ` for `T v`; then
`‖T v‖ = |(φ ∘ T) v| ≤ ‖φ ∘ T‖ ‖v‖` and `‖φ ∘ T‖² = ∑ⱼ |φ(T bⱼ)|² ≤ ∑ⱼ ‖T bⱼ‖²`.) -/
theorem norm_sq_apply_le_tsum (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] E)
    (hT : Summable fun j => ‖T (b j)‖ ^ 2) (v : H) :
    ‖T v‖ ^ 2 ≤ (∑' j, ‖T (b j)‖ ^ 2) * ‖v‖ ^ 2 := by
  obtain ⟨φ, hφ, hφv⟩ := exists_dual_vector'' ℂ (T v)
  have h1 := hasSum_norm_sq_functional b (φ ∘L T)
  have h2 : ‖φ ∘L T‖ ^ 2 ≤ ∑' j, ‖T (b j)‖ ^ 2 := by
    refine hasSum_le (fun j => ?_) h1 hT.hasSum
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖(φ ∘L T) (b j)‖ ≤ ‖φ‖ * ‖T (b j)‖ := φ.le_opNorm _
      _ ≤ 1 * ‖T (b j)‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
      _ = ‖T (b j)‖ := one_mul _
  have h3 : ‖(φ ∘L T) v‖ = ‖T v‖ := by
    rw [ContinuousLinearMap.comp_apply, hφv]
    simp
  calc ‖T v‖ ^ 2 = ‖(φ ∘L T) v‖ ^ 2 := by rw [h3]
    _ ≤ (‖φ ∘L T‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((φ ∘L T).le_opNorm v) 2
    _ = ‖φ ∘L T‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
    _ ≤ (∑' j, ‖T (b j)‖ ^ 2) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

end

end HilbertSchmidt

open HilbertSchmidt

variable {ι₁ ι₂ ι₃ H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

/-! ### The Hilbert–Schmidt norm bounds the amplitude (sentence after Eq. (14)) -/

/-- Summing the squared matrix elements `|⟨i|P(|j⟩,|k⟩)|²` first over the outgoing leg `i`
(Parseval) shows that the Hilbert–Schmidt sum equals `∑_{j,k} ‖P(|j⟩,|k⟩)‖²`.  Here `P` and the
families `c₂`, `c₃` inserted in the holes are arbitrary. -/
theorem hasSum_matrixElem_iff {X₂ X₃ : Type*} (b₁ : HilbertBasis ι₁ ℂ H₁) (c₂ : ι₂ → X₂)
    (c₃ : ι₃ → X₃) (P : X₂ → X₃ → H₁) {S : ℝ} :
    HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖⟪b₁ p.1, P (c₂ p.2.1) (c₃ p.2.2)⟫_ℂ‖ ^ 2) S ↔
      HasSum (fun q : ι₂ × ι₃ => ‖P (c₂ q.1) (c₃ q.2)‖ ^ 2) S := by
  rw [← hasSum_reindex (Equiv.prodComm (ι₂ × ι₃) ι₁)
    (g := fun r : (ι₂ × ι₃) × ι₁ => ‖⟪b₁ r.2, P (c₂ r.1.1) (c₃ r.1.2)⟫_ℂ‖ ^ 2) (fun _ => rfl)]
  constructor
  · intro h
    exact HasSum.prod_fiberwise h fun q => hasSum_norm_sq_coeff b₁ (P (c₂ q.1) (c₃ q.2))
  · intro h
    exact hasSum_prod_of_fiber (fun p => sq_nonneg _)
      (fun q => hasSum_norm_sq_coeff b₁ (P (c₂ q.1) (c₃ q.2))) h

/-- Every squared matrix element is bounded by the Hilbert–Schmidt sum. -/
theorem sq_matrixElem_le_hilbertSchmidt {X₂ X₃ : Type*} (b₁ : ι₁ → H₁) (c₂ : ι₂ → X₂)
    (c₃ : ι₃ → X₃) (P : X₂ → X₃ → H₁) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖⟪b₁ p.1, P (c₂ p.2.1) (c₃ p.2.2)⟫_ℂ‖ ^ 2) S)
    (i : ι₁) (j : ι₂) (k : ι₃) : ‖⟪b₁ i, P (c₂ j) (c₃ k)⟫_ℂ‖ ^ 2 ≤ S :=
  le_hasSum hS (i, j, k) fun _ _ => sq_nonneg _

/-- "Filling them with vacua leaves a disk, so we normalize `P(|0⟩,|0⟩) = |0⟩`": with this
normalization (the vacua being members of orthonormal families) the squared Hilbert–Schmidt norm
is at least `1`.  In particular Eq. (14) requires `I⁽³⁾(1/2) ≥ 0`. -/
theorem one_le_hilbertSchmidt_of_vacuum {X₂ X₃ : Type*} (b₁ : ι₁ → H₁) (c₂ : ι₂ → X₂)
    (c₃ : ι₃ → X₃) (P : X₂ → X₃ → H₁) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖⟪b₁ p.1, P (c₂ p.2.1) (c₃ p.2.2)⟫_ℂ‖ ^ 2) S)
    (i₀ : ι₁) (j₀ : ι₂) (k₀ : ι₃) (hnorm : ‖b₁ i₀‖ = 1) (hvac : P (c₂ j₀) (c₃ k₀) = b₁ i₀) :
    1 ≤ S := by
  have h := sq_matrixElem_le_hilbertSchmidt b₁ c₂ c₃ P hS i₀ j₀ k₀
  rw [hvac, inner_self_eq_norm_sq_to_K, hnorm] at h
  simpa using h

variable [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]

/-- A bounded bilinear map (into any normed space `E`) with square-summable values on a pair of
Hilbert bases is bounded by the Hilbert–Schmidt sum: `‖P(v,w)‖² ≤ S ‖v‖² ‖w‖²`. -/
theorem norm_sq_apply_le_of_hasSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b₂ : HilbertBasis ι₂ ℂ H₂) (b₃ : HilbertBasis ι₃ ℂ H₃)
    (P : H₂ →L[ℂ] H₃ →L[ℂ] E) {S : ℝ}
    (hS : HasSum (fun q : ι₂ × ι₃ => ‖P (b₂ q.1) (b₃ q.2)‖ ^ 2) S) (v : H₂) (w : H₃) :
    ‖P v w‖ ^ 2 ≤ S * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  have hfib : ∀ j, Summable fun k => ‖P (b₂ j) (b₃ k)‖ ^ 2 := fun j =>
    hS.summable.prod_factor j
  have hrow : HasSum (fun j => ∑' k, ‖P (b₂ j) (b₃ k)‖ ^ 2) S :=
    hS.prod_fiberwise fun j => (hfib j).hasSum
  have hle : ∀ j, ‖P.flip w (b₂ j)‖ ^ 2 ≤ (∑' k, ‖P (b₂ j) (b₃ k)‖ ^ 2) * ‖w‖ ^ 2 := fun j => by
    rw [ContinuousLinearMap.flip_apply]
    exact norm_sq_apply_le_tsum b₃ (P (b₂ j)) (hfib j) w
  have hsum : Summable fun j => ‖P.flip w (b₂ j)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) hle (hrow.summable.mul_right _)
  have h1 := norm_sq_apply_le_tsum b₂ (P.flip w) hsum v
  have h2 : ∑' j, ‖P.flip w (b₂ j)‖ ^ 2 ≤ S * ‖w‖ ^ 2 :=
    hasSum_le hle hsum.hasSum (hrow.mul_right _)
  rw [ContinuousLinearMap.flip_apply] at h1
  calc ‖P v w‖ ^ 2 ≤ (∑' j, ‖P.flip w (b₂ j)‖ ^ 2) * ‖v‖ ^ 2 := h1
    _ ≤ (S * ‖w‖ ^ 2) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = S * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by ring

omit [CompleteSpace H₁] in
/-- The operator form of the Hilbert–Schmidt bound: `‖P(v,w)‖ ≤ ‖P‖_HS ‖v‖ ‖w‖`. -/
theorem norm_apply_le_hilbertSchmidt (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (b₃ : HilbertBasis ι₃ ℂ H₃) (P : H₂ →L[ℂ] H₃ →L[ℂ] H₁) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖⟪b₁ p.1, P (b₂ p.2.1) (b₃ p.2.2)⟫_ℂ‖ ^ 2) S)
    (v : H₂) (w : H₃) : ‖P v w‖ ≤ Real.sqrt S * ‖v‖ * ‖w‖ := by
  have hS0 : 0 ≤ S := hS.nonneg fun p => sq_nonneg _
  have h := norm_sq_apply_le_of_hasSum b₂ b₃ P
    ((hasSum_matrixElem_iff b₁ (fun j => b₂ j) (fun k => b₃ k) (fun x y => P x y)).mp hS) v w
  have h' : ‖P v w‖ ^ 2 ≤ (Real.sqrt S * ‖v‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hS0]
    exact h
  exact le_of_sq_le_sq h' (by positivity)

omit [CompleteSpace H₁] in
/-- **The Hilbert–Schmidt norm bounds the amplitude** ("This bounds the amplitude for any three
unit bulk states", after Eq. (14)).  If the squared matrix elements `|⟨i|P(|j⟩,|k⟩)|²` of a
bounded bilinear map in Hilbert bases of the three legs sum to `S = ‖P‖_HS²`, then
`|⟨ψ|P(v,w)⟩| ≤ √S ‖ψ‖ ‖v‖ ‖w‖` for all vectors. -/
theorem trilinear_le_hilbertSchmidt (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (b₃ : HilbertBasis ι₃ ℂ H₃) (P : H₂ →L[ℂ] H₃ →L[ℂ] H₁) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖⟪b₁ p.1, P (b₂ p.2.1) (b₃ p.2.2)⟫_ℂ‖ ^ 2) S)
    (ψ : H₁) (v : H₂) (w : H₃) :
    ‖⟪ψ, P v w⟫_ℂ‖ ≤ Real.sqrt S * ‖ψ‖ * ‖v‖ * ‖w‖ := by
  calc ‖⟪ψ, P v w⟫_ℂ‖ ≤ ‖ψ‖ * ‖P v w‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (Real.sqrt S * ‖v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (norm_apply_le_hilbertSchmidt b₁ b₂ b₃ P hS v w) (norm_nonneg _)
    _ = Real.sqrt S * ‖ψ‖ * ‖v‖ * ‖w‖ := by ring

omit [CompleteSpace H₁] in
/-- Eq. (14) implies the trilinear bound used in the main development (`BulkCFT.P_bound`):
if `‖P‖_HS² ≤ e^{2I}`, i.e. `log ‖P‖_HS ≤ I`, then `|⟨ψ|P(v,w)⟩| ≤ e^{I} ‖ψ‖ ‖v‖ ‖w‖`. -/
theorem trilinear_le_exp_of_hilbertSchmidt (b₁ : HilbertBasis ι₁ ℂ H₁)
    (b₂ : HilbertBasis ι₂ ℂ H₂) (b₃ : HilbertBasis ι₃ ℂ H₃) (P : H₂ →L[ℂ] H₃ →L[ℂ] H₁)
    {S I : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖⟪b₁ p.1, P (b₂ p.2.1) (b₃ p.2.2)⟫_ℂ‖ ^ 2) S)
    (hI : S ≤ Real.exp (2 * I)) (ψ : H₁) (v : H₂) (w : H₃) :
    ‖⟪ψ, P v w⟫_ℂ‖ ≤ Real.exp I * ‖ψ‖ * ‖v‖ * ‖w‖ := by
  have hsqrt : Real.sqrt S ≤ Real.exp I := by
    have h := Real.sqrt_le_sqrt hI
    rwa [show 2 * I = I + I by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos I).le] at h
  refine (trilinear_le_hilbertSchmidt b₁ b₂ b₃ P hS ψ v w).trans ?_
  gcongr

/-! ### The sewing relation (display of Sec. S3) -/

/-- **The scalar in the sewing relation** (Sec. S3).  Let `W_old`, `W_new` be the exterior
amplitudes before and after one cap is made round, `V` the unitary implementing the
reparametrization of that cap (the first leg), and `κ` the scalar in the sewing relation
`W_new(V v₁, v₂, v₃) = κ W_old(v₁, v₂, v₃)`.  If `W_old` is normalized on three vacua and, with
the other two caps filled by vacua, the exterior of the new round disk prepares the vacuum bra
(`W_new(x, Ω₂, Ω₃) = ⟨Ω₁|x⟩`), then `κ = ⟨0|V|0⟩` and `|κ| ≤ 1`.

Only these three relations are used: the amplitudes may be arbitrary functions, and the three
legs may carry different spaces.  The case of one space `H` and one vacuum `Ω` on all three legs
is `Ω₁ = Ω₂ = Ω₃ = Ω`. -/
theorem sewing_scalar {K₁ K₂ K₃ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    (Wold Wnew : K₁ → K₂ → K₃ → ℂ) (V : K₁ ≃ₗᵢ[ℂ] K₁) (Ω₁ : K₁) (Ω₂ : K₂) (Ω₃ : K₃)
    (hΩ : ‖Ω₁‖ = 1) (κ : ℂ)
    (hsew : ∀ v₁ v₂ v₃, Wnew (V v₁) v₂ v₃ = κ * Wold v₁ v₂ v₃)
    (hold : Wold Ω₁ Ω₂ Ω₃ = 1) (hnew : ∀ x, Wnew x Ω₂ Ω₃ = ⟪Ω₁, x⟫_ℂ) :
    κ = ⟪Ω₁, V Ω₁⟫_ℂ ∧ ‖κ‖ ≤ 1 := by
  have hκ : κ = ⟪Ω₁, V Ω₁⟫_ℂ := by
    have h := hsew Ω₁ Ω₂ Ω₃
    rw [hold, mul_one, hnew] at h
    exact h.symm
  refine ⟨hκ, ?_⟩
  rw [hκ]
  calc ‖⟪Ω₁, V Ω₁⟫_ℂ‖ ≤ ‖Ω₁‖ * ‖V Ω₁‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [LinearIsometryEquiv.norm_map, hΩ, mul_one]

/-! ### Hilbert–Schmidt sums of trilinear forms, one leg at a time -/

omit [CompleteSpace H₂] [CompleteSpace H₃] in
/-- The Hilbert–Schmidt sum of a bounded trilinear form, with the first leg summed first:
`∑_{i,j,k} |W(bᵢ, c_j, c_k)|² = ∑_{j,k} ‖W(·, c_j, c_k)‖²`. -/
theorem hasSum_form_iff_leg₁ (b₁ : HilbertBasis ι₁ ℂ H₁) (c₂ : ι₂ → H₂) (c₃ : ι₃ → H₃)
    (W : H₁ →L[ℂ] H₂ →L[ℂ] H₃ →L[ℂ] ℂ) {S : ℝ} :
    HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W (b₁ p.1) (c₂ p.2.1) (c₃ p.2.2)‖ ^ 2) S ↔
      HasSum (fun q : ι₂ × ι₃ => ‖(W.flip (c₂ q.1)).flip (c₃ q.2)‖ ^ 2) S := by
  rw [← hasSum_leg_iff b₁ (fun q : ι₂ × ι₃ => (W.flip (c₂ q.1)).flip (c₃ q.2))]
  exact (hasSum_reindex (Equiv.prodComm (ι₂ × ι₃) ι₁) (fun _ => rfl)).symm

omit [CompleteSpace H₁] [CompleteSpace H₃] in
/-- The Hilbert–Schmidt sum of a bounded trilinear form, with the second leg summed first. -/
theorem hasSum_form_iff_leg₂ (c₁ : ι₁ → H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (c₃ : ι₃ → H₃)
    (W : H₁ →L[ℂ] H₂ →L[ℂ] H₃ →L[ℂ] ℂ) {S : ℝ} :
    HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W (c₁ p.1) (b₂ p.2.1) (c₃ p.2.2)‖ ^ 2) S ↔
      HasSum (fun q : ι₁ × ι₃ => ‖(W (c₁ q.1)).flip (c₃ q.2)‖ ^ 2) S := by
  rw [← hasSum_leg_iff b₂ (fun q : ι₁ × ι₃ => (W (c₁ q.1)).flip (c₃ q.2))]
  exact (hasSum_reindex (middleEquiv ι₁ ι₂ ι₃) (fun _ => rfl)).symm

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The Hilbert–Schmidt sum of a bounded trilinear form, with the third leg summed first. -/
theorem hasSum_form_iff_leg₃ (c₁ : ι₁ → H₁) (c₂ : ι₂ → H₂) (b₃ : HilbertBasis ι₃ ℂ H₃)
    (W : H₁ →L[ℂ] H₂ →L[ℂ] H₃ →L[ℂ] ℂ) {S : ℝ} :
    HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W (c₁ p.1) (c₂ p.2.1) (b₃ p.2.2)‖ ^ 2) S ↔
      HasSum (fun q : ι₁ × ι₂ => ‖W (c₁ q.1) (c₂ q.2)‖ ^ 2) S := by
  rw [← hasSum_leg_iff b₃ (fun q : ι₁ × ι₂ => W (c₁ q.1) (c₂ q.2))]
  exact (hasSum_reindex (Equiv.prodAssoc ι₁ ι₂ ι₃) (fun _ => rfl)).symm

/-- **The squared Hilbert–Schmidt norm of a bounded trilinear form does not depend on the
orthonormal bases** "on the three circles" (not even on their index types). -/
theorem hasSum_hilbertSchmidt_basis_indep {ι₁' ι₂' ι₃' : Type*}
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (b₃ : HilbertBasis ι₃ ℂ H₃)
    (b₁' : HilbertBasis ι₁' ℂ H₁) (b₂' : HilbertBasis ι₂' ℂ H₂) (b₃' : HilbertBasis ι₃' ℂ H₃)
    (W : H₁ →L[ℂ] H₂ →L[ℂ] H₃ →L[ℂ] ℂ) {S : ℝ} :
    HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)‖ ^ 2) S ↔
      HasSum (fun p : ι₁' × ι₂' × ι₃' => ‖W (b₁' p.1) (b₂' p.2.1) (b₃' p.2.2)‖ ^ 2) S := by
  have e₁ := (hasSum_form_iff_leg₁ b₁ (fun j => b₂ j) (fun k => b₃ k) W (S := S)).trans
    (hasSum_form_iff_leg₁ b₁' (fun j => b₂ j) (fun k => b₃ k) W).symm
  have e₂ := (hasSum_form_iff_leg₂ (fun i => b₁' i) b₂ (fun k => b₃ k) W (S := S)).trans
    (hasSum_form_iff_leg₂ (fun i => b₁' i) b₂' (fun k => b₃ k) W).symm
  have e₃ := (hasSum_form_iff_leg₃ (fun i => b₁' i) (fun j => b₂' j) b₃ W (S := S)).trans
    (hasSum_form_iff_leg₃ (fun i => b₁' i) (fun j => b₂' j) b₃' W).symm
  exact e₁.trans (e₂.trans e₃)

/-- Unitary invariance of the Hilbert–Schmidt norm in all three legs: reparametrizing the three
circles by unitaries ("these disk automorphisms preserve … the norm") does not change the sum. -/
theorem hasSum_hilbertSchmidt_comp_unitary
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (b₃ : HilbertBasis ι₃ ℂ H₃)
    (A : H₁ ≃ₗᵢ[ℂ] H₁) (B : H₂ ≃ₗᵢ[ℂ] H₂) (C : H₃ ≃ₗᵢ[ℂ] H₃)
    (W : H₁ →L[ℂ] H₂ →L[ℂ] H₃ →L[ℂ] ℂ) {S : ℝ} :
    HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W (A (b₁ p.1)) (B (b₂ p.2.1)) (C (b₃ p.2.2))‖ ^ 2) S ↔
      HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)‖ ^ 2) S :=
  hasSum_hilbertSchmidt_basis_indep (mapBasis b₁ A) (mapBasis b₂ B) (mapBasis b₃ C) b₁ b₂ b₃ W

/-- **The Hilbert–Schmidt norm bounds a trilinear form** (such as the exterior amplitude `W` of
Sec. S3): `|W(x,y,z)| ≤ ‖W‖_HS ‖x‖ ‖y‖ ‖z‖`.  This is `trilinear_le_hilbertSchmidt` for forms. -/
theorem form_le_hilbertSchmidt (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (b₃ : HilbertBasis ι₃ ℂ H₃) (W : H₁ →L[ℂ] H₂ →L[ℂ] H₃ →L[ℂ] ℂ) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)‖ ^ 2) S)
    (x : H₁) (y : H₂) (z : H₃) : ‖W x y z‖ ≤ Real.sqrt S * ‖x‖ * ‖y‖ * ‖z‖ := by
  have hS0 : 0 ≤ S := hS.nonneg fun p => sq_nonneg _
  have h := norm_sq_apply_le_of_hasSum b₁ b₂ W
    ((hasSum_form_iff_leg₃ (fun i => b₁ i) (fun j => b₂ j) b₃ W).mp hS) x y
  have h' : ‖W x y‖ ^ 2 ≤ (Real.sqrt S * ‖x‖ * ‖y‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hS0]
    exact h
  have h'' : ‖W x y‖ ≤ Real.sqrt S * ‖x‖ * ‖y‖ := le_of_sq_le_sq h' (by positivity)
  calc ‖W x y z‖ ≤ ‖W x y‖ * ‖z‖ := (W x y).le_opNorm z
    _ ≤ (Real.sqrt S * ‖x‖ * ‖y‖) * ‖z‖ := mul_le_mul_of_nonneg_right h'' (norm_nonneg _)

omit [CompleteSpace H₂] [CompleteSpace H₃] in
/-- **Unitary invariance of the Hilbert–Schmidt norm in one leg** (display of Sec. S3):
if `W_new(V v₁, v₂, v₃) = κ W_old(v₁, v₂, v₃)` for a unitary `V`, then
`‖W_new‖² = |κ|² ‖W_old‖²`.  (Only the first leg needs an orthonormal basis; the other two
families are arbitrary.) -/
theorem sewing_hilbertSchmidt (b₁ : HilbertBasis ι₁ ℂ H₁) (c₂ : ι₂ → H₂) (c₃ : ι₃ → H₃)
    (Wold Wnew : H₁ →L[ℂ] H₂ →L[ℂ] H₃ →L[ℂ] ℂ) (V : H₁ ≃ₗᵢ[ℂ] H₁) (κ : ℂ)
    (hsew : ∀ v₁ v₂ v₃, Wnew (V v₁) v₂ v₃ = κ * Wold v₁ v₂ v₃) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖Wold (b₁ p.1) (c₂ p.2.1) (c₃ p.2.2)‖ ^ 2) S) :
    HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖Wnew (b₁ p.1) (c₂ p.2.1) (c₃ p.2.2)‖ ^ 2)
      (‖κ‖ ^ 2 * S) := by
  rw [hasSum_form_iff_leg₁] at hS ⊢
  have key : ∀ q : ι₂ × ι₃, ‖(Wnew.flip (c₂ q.1)).flip (c₃ q.2)‖ ^ 2
      = ‖κ‖ ^ 2 * ‖(Wold.flip (c₂ q.1)).flip (c₃ q.2)‖ ^ 2 := fun q => by
    rw [norm_functional_of_comp_unitary V κ ((Wold.flip (c₂ q.1)).flip (c₃ q.2))
      ((Wnew.flip (c₂ q.1)).flip (c₃ q.2)) (fun x => hsew x _ _), mul_pow]
  simp only [key]
  exact hS.mul_left _

omit [CompleteSpace H₁] [CompleteSpace H₃] in
/-- `sewing_hilbertSchmidt` for a reparametrization of the second leg. -/
theorem sewing_hilbertSchmidt_leg₂ (c₁ : ι₁ → H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (c₃ : ι₃ → H₃)
    (Wold Wnew : H₁ →L[ℂ] H₂ →L[ℂ] H₃ →L[ℂ] ℂ) (V : H₂ ≃ₗᵢ[ℂ] H₂) (κ : ℂ)
    (hsew : ∀ v₁ v₂ v₃, Wnew v₁ (V v₂) v₃ = κ * Wold v₁ v₂ v₃) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖Wold (c₁ p.1) (b₂ p.2.1) (c₃ p.2.2)‖ ^ 2) S) :
    HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖Wnew (c₁ p.1) (b₂ p.2.1) (c₃ p.2.2)‖ ^ 2)
      (‖κ‖ ^ 2 * S) := by
  rw [hasSum_form_iff_leg₂] at hS ⊢
  have key : ∀ q : ι₁ × ι₃, ‖(Wnew (c₁ q.1)).flip (c₃ q.2)‖ ^ 2
      = ‖κ‖ ^ 2 * ‖(Wold (c₁ q.1)).flip (c₃ q.2)‖ ^ 2 := fun q => by
    rw [norm_functional_of_comp_unitary V κ ((Wold (c₁ q.1)).flip (c₃ q.2))
      ((Wnew (c₁ q.1)).flip (c₃ q.2)) (fun x => hsew _ x _), mul_pow]
  simp only [key]
  exact hS.mul_left _

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- `sewing_hilbertSchmidt` for a reparametrization of the third leg. -/
theorem sewing_hilbertSchmidt_leg₃ (c₁ : ι₁ → H₁) (c₂ : ι₂ → H₂) (b₃ : HilbertBasis ι₃ ℂ H₃)
    (Wold Wnew : H₁ →L[ℂ] H₂ →L[ℂ] H₃ →L[ℂ] ℂ) (V : H₃ ≃ₗᵢ[ℂ] H₃) (κ : ℂ)
    (hsew : ∀ v₁ v₂ v₃, Wnew v₁ v₂ (V v₃) = κ * Wold v₁ v₂ v₃) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖Wold (c₁ p.1) (c₂ p.2.1) (b₃ p.2.2)‖ ^ 2) S) :
    HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖Wnew (c₁ p.1) (c₂ p.2.1) (b₃ p.2.2)‖ ^ 2)
      (‖κ‖ ^ 2 * S) := by
  rw [hasSum_form_iff_leg₃] at hS ⊢
  have key : ∀ q : ι₁ × ι₂, ‖Wnew (c₁ q.1) (c₂ q.2)‖ ^ 2
      = ‖κ‖ ^ 2 * ‖Wold (c₁ q.1) (c₂ q.2)‖ ^ 2 := fun q => by
    rw [norm_functional_of_comp_unitary V κ (Wold (c₁ q.1) (c₂ q.2))
      (Wnew (c₁ q.1) (c₂ q.2)) (fun x => hsew _ _ x), mul_pow]
  simp only [key]
  exact hS.mul_left _

/-- **One sewing step does not increase the Hilbert–Schmidt norm** (display of Sec. S3,
`‖W_new‖ = |⟨0|V|0⟩| ‖W_old‖ ≤ ‖W_old‖`).  Under the hypotheses of `sewing_scalar` for bounded
trilinear forms on one space `H` with Hilbert basis `b` and vacuum `Ω`:
`κ = ⟨0|V|0⟩`, `|κ| ≤ 1`, `‖W_new‖² = |κ|² ‖W_old‖²`, and `|κ|² ‖W_old‖² ≤ ‖W_old‖²`. -/
theorem sewing_hilbertSchmidt_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (Wold Wnew : H →L[ℂ] H →L[ℂ] H →L[ℂ] ℂ)
    (V : H ≃ₗᵢ[ℂ] H) (Ω : H) (hΩ : ‖Ω‖ = 1) (κ : ℂ)
    (hsew : ∀ v₁ v₂ v₃, Wnew (V v₁) v₂ v₃ = κ * Wold v₁ v₂ v₃)
    (hold : Wold Ω Ω Ω = 1) (hnew : ∀ x, Wnew x Ω Ω = ⟪Ω, x⟫_ℂ) {S : ℝ}
    (hS : HasSum (fun p : ι × ι × ι => ‖Wold (b p.1) (b p.2.1) (b p.2.2)‖ ^ 2) S) :
    κ = ⟪Ω, V Ω⟫_ℂ ∧ ‖κ‖ ≤ 1 ∧
      HasSum (fun p : ι × ι × ι => ‖Wnew (b p.1) (b p.2.1) (b p.2.2)‖ ^ 2) (‖κ‖ ^ 2 * S) ∧
      ‖κ‖ ^ 2 * S ≤ S := by
  obtain ⟨h1, h2⟩ := sewing_scalar (fun x y z => Wold x y z) (fun x y z => Wnew x y z) V Ω Ω Ω
    hΩ κ hsew hold hnew
  have hS0 : 0 ≤ S := hS.nonneg fun p => sq_nonneg _
  refine ⟨h1, h2, sewing_hilbertSchmidt b (fun j => b j) (fun k => b k) Wold Wnew V κ hsew hS, ?_⟩
  have : ‖κ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
  exact mul_le_of_le_one_left hS0 this

/-! ### Iterating the sewing step (Koebe's iteration, Sec. S3) -/

section iteration

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- One step of Koebe's iteration at the level of amplitudes (Sec. S3): one of the three caps is
made round; its states are reparametrized by the unitary `V`, the sewing relation holds with the
scalar `κ` in that leg, and, with the other two caps filled by vacua, the exterior of the new
round disk prepares the vacuum bra.  The three disjuncts are the three possible legs ("as the
iteration cycles through the caps"). -/
def SewingStep (Ω : H) (Wold Wnew : H →L[ℂ] H →L[ℂ] H →L[ℂ] ℂ) (V : H ≃ₗᵢ[ℂ] H) (κ : ℂ) : Prop :=
  ((∀ v₁ v₂ v₃, Wnew (V v₁) v₂ v₃ = κ * Wold v₁ v₂ v₃) ∧ ∀ x, Wnew x Ω Ω = ⟪Ω, x⟫_ℂ) ∨
  ((∀ v₁ v₂ v₃, Wnew v₁ (V v₂) v₃ = κ * Wold v₁ v₂ v₃) ∧ ∀ x, Wnew Ω x Ω = ⟪Ω, x⟫_ℂ) ∨
  ((∀ v₁ v₂ v₃, Wnew v₁ v₂ (V v₃) = κ * Wold v₁ v₂ v₃) ∧ ∀ x, Wnew Ω Ω x = ⟪Ω, x⟫_ℂ)

variable {Ω : H} {Wold Wnew : H →L[ℂ] H →L[ℂ] H →L[ℂ] ℂ} {V : H ≃ₗᵢ[ℂ] H} {κ : ℂ}

/-- After a sewing step the new amplitude is again normalized on three vacua
("Both amplitudes equal one on three vacuum states"). -/
theorem SewingStep.vacuum (h : SewingStep Ω Wold Wnew V κ) (hΩ : ‖Ω‖ = 1) : Wnew Ω Ω Ω = 1 := by
  have h1 : ⟪Ω, Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]
    simp
  rcases h with ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ <;> rw [hv, h1]

/-- The scalar of a sewing step is the vacuum expectation value of the reparametrization, and has
modulus at most one. -/
theorem SewingStep.scalar (h : SewingStep Ω Wold Wnew V κ) (hΩ : ‖Ω‖ = 1)
    (hold : Wold Ω Ω Ω = 1) : κ = ⟪Ω, V Ω⟫_ℂ ∧ ‖κ‖ ≤ 1 := by
  rcases h with ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩
  · exact sewing_scalar (fun x y z => Wold x y z) (fun x y z => Wnew x y z) V Ω Ω Ω hΩ κ
      hs hold hv
  · exact sewing_scalar (fun y x z => Wold x y z) (fun y x z => Wnew x y z) V Ω Ω Ω hΩ κ
      (fun v₁ v₂ v₃ => hs v₂ v₁ v₃) hold hv
  · exact sewing_scalar (fun z x y => Wold x y z) (fun z x y => Wnew x y z) V Ω Ω Ω hΩ κ
      (fun v₁ v₂ v₃ => hs v₂ v₃ v₁) hold hv

/-- **The hypotheses of a sewing step are consistent.**  For every unit vector `Ω` and every
unitary `V` with `⟨Ω|V|Ω⟩ ≠ 0` there are bounded trilinear forms `W_old`, `W_new`, with `W_old`
normalized on three vacua, related by a sewing step with scalar `κ = ⟨Ω|V|Ω⟩` (which may have
modulus `< 1`).  Explicitly `W_new(x,y,z) = ⟨Ω|x⟩⟨Ω|y⟩⟨Ω|z⟩` and
`W_old(x,y,z) = κ⁻¹ W_new(V x, y, z)`. -/
theorem exists_sewingStep (Ω : H) (hΩ : ‖Ω‖ = 1) (V : H ≃ₗᵢ[ℂ] H) (hV : ⟪Ω, V Ω⟫_ℂ ≠ 0) :
    ∃ Wold Wnew : H →L[ℂ] H →L[ℂ] H →L[ℂ] ℂ,
      Wold Ω Ω Ω = 1 ∧ SewingStep Ω Wold Wnew V ⟪Ω, V Ω⟫_ℂ := by
  let W : H →L[ℂ] H →L[ℂ] H →L[ℂ] ℂ :=
    (innerSL ℂ Ω).smulRight ((innerSL ℂ Ω).smulRight (innerSL ℂ Ω))
  have hW : ∀ x y z, W x y z = ⟪Ω, x⟫_ℂ * (⟪Ω, y⟫_ℂ * ⟪Ω, z⟫_ℂ) := fun x y z => by simp [W]
  have hΩΩ : ⟪Ω, Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]
    simp
  refine ⟨(⟪Ω, V Ω⟫_ℂ)⁻¹ • (W ∘L (V : H →L[ℂ] H)), W, ?_, Or.inl ⟨?_, ?_⟩⟩
  · change (⟪Ω, V Ω⟫_ℂ)⁻¹ * W (V Ω) Ω Ω = 1
    rw [hW, hΩΩ, mul_one, mul_one, inv_mul_cancel₀ hV]
  · intro v₁ v₂ v₃
    change W (V v₁) v₂ v₃ = ⟪Ω, V Ω⟫_ℂ * ((⟪Ω, V Ω⟫_ℂ)⁻¹ * W (V v₁) v₂ v₃)
    rw [mul_inv_cancel_left₀ hV]
  · intro x
    rw [hW, hΩΩ, mul_one, mul_one]

variable [CompleteSpace H]

/-- A sewing step multiplies the squared Hilbert–Schmidt norm by `|κ|²`. -/
theorem SewingStep.hasSum {ι₁ ι₂ ι₃ : Type*} (h : SewingStep Ω Wold Wnew V κ)
    (b₁ : HilbertBasis ι₁ ℂ H) (b₂ : HilbertBasis ι₂ ℂ H) (b₃ : HilbertBasis ι₃ ℂ H) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖Wold (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)‖ ^ 2) S) :
    HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖Wnew (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)‖ ^ 2)
      (‖κ‖ ^ 2 * S) := by
  rcases h with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
  · exact sewing_hilbertSchmidt b₁ (fun j => b₂ j) (fun k => b₃ k) Wold Wnew V κ hs hS
  · exact sewing_hilbertSchmidt_leg₂ (fun i => b₁ i) b₂ (fun k => b₃ k) Wold Wnew V κ hs hS
  · exact sewing_hilbertSchmidt_leg₃ (fun i => b₁ i) (fun j => b₂ j) b₃ Wold Wnew V κ hs hS

/-- **Iterating the sewing step** ("Each step multiplies the norm by `|⟨0|V|0⟩| ≤ 1` …
Iterating gives …").  Let `W 0, W 1, …` be bounded trilinear forms such that `W 0` is normalized
on three vacua and each `W (n+1)` arises from `W n` by a sewing step with unitary `V n` and
scalar `κ n`, in any of the three legs.  Then every `κ n` equals `⟨0|V n|0⟩` and has modulus
`≤ 1`, and `‖W n‖² = ‖W 0‖² ∏_{m<n} |κ m|² ≤ ‖W 0‖²`. -/
theorem sewing_iteration {ι₁ ι₂ ι₃ : Type*} (b₁ : HilbertBasis ι₁ ℂ H)
    (b₂ : HilbertBasis ι₂ ℂ H) (b₃ : HilbertBasis ι₃ ℂ H) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (W : ℕ → H →L[ℂ] H →L[ℂ] H →L[ℂ] ℂ) (V : ℕ → H ≃ₗᵢ[ℂ] H) (κ : ℕ → ℂ)
    (h0 : W 0 Ω Ω Ω = 1) (hstep : ∀ n, SewingStep Ω (W n) (W (n + 1)) (V n) (κ n)) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W 0 (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)‖ ^ 2) S) :
    (∀ n, κ n = ⟪Ω, V n Ω⟫_ℂ ∧ ‖κ n‖ ≤ 1) ∧
      ∀ n, HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W n (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)‖ ^ 2)
          (S * ∏ m ∈ Finset.range n, ‖κ m‖ ^ 2) ∧
        S * ∏ m ∈ Finset.range n, ‖κ m‖ ^ 2 ≤ S := by
  have hvac : ∀ n, W n Ω Ω Ω = 1 := by
    intro n
    cases n with
    | zero => exact h0
    | succ n => exact (hstep n).vacuum hΩ
  have hκ : ∀ n, κ n = ⟪Ω, V n Ω⟫_ℂ ∧ ‖κ n‖ ≤ 1 := fun n => (hstep n).scalar hΩ (hvac n)
  have hS0 : 0 ≤ S := hS.nonneg fun p => sq_nonneg _
  refine ⟨hκ, fun n => ⟨?_, ?_⟩⟩
  · induction n with
    | zero => simpa using hS
    | succ n ih =>
      have h := (hstep n).hasSum b₁ b₂ b₃ ih
      have e : ‖κ n‖ ^ 2 * (S * ∏ m ∈ Finset.range n, ‖κ m‖ ^ 2)
          = S * ∏ m ∈ Finset.range (n + 1), ‖κ m‖ ^ 2 := by
        rw [Finset.prod_range_succ]
        ring
      rwa [e] at h
  · have hprod : ∏ m ∈ Finset.range n, ‖κ m‖ ^ 2 ≤ 1 :=
      Finset.prod_le_one₀ (fun m _ => sq_nonneg _)
        (fun m _ => pow_le_one₀ (norm_nonneg _) (hκ m).2)
    exact mul_le_of_le_one_right hS0 hprod

end iteration

/-! ### Lower semicontinuity of the Hilbert–Schmidt norm (end of the second paragraph of S3) -/

/-- **Lower semicontinuity of the Hilbert–Schmidt norm** ("Summing their squared moduli first
over any finite set of states proves `‖P‖_HS ≤ ‖W‖`").  If the matrix elements `a n i` converge
to `a' i` for every `i` and, for each finite set `s` of states, the partial sums
`∑_{i ∈ s} ‖a n i‖²` are eventually at most `M`, then `∑ᵢ ‖a' i‖²` converges and is at most `M`.

This is stated for an arbitrary nontrivial filter and with the bound required only eventually;
`hilbertSchmidt_le_of_tendsto_atTop` is the version for sequences with a bound for all `n`. -/
theorem hilbertSchmidt_le_of_tendsto {τ 𝔫 E : Type*} [SeminormedAddCommGroup E] {l : Filter 𝔫}
    [l.NeBot] (a : 𝔫 → τ → E) (a' : τ → E) (M : ℝ)
    (hlim : ∀ i, Tendsto (fun n => a n i) l (𝓝 (a' i)))
    (hM : ∀ s : Finset τ, ∀ᶠ n in l, ∑ i ∈ s, ‖a n i‖ ^ 2 ≤ M) :
    Summable (fun i => ‖a' i‖ ^ 2) ∧ ∑' i, ‖a' i‖ ^ 2 ≤ M := by
  have key : ∀ s : Finset τ, ∑ i ∈ s, ‖a' i‖ ^ 2 ≤ M := by
    intro s
    have ht : Tendsto (fun n => ∑ i ∈ s, ‖a n i‖ ^ 2) l (𝓝 (∑ i ∈ s, ‖a' i‖ ^ 2)) :=
      tendsto_finsetSum s fun i _ => ((hlim i).norm).pow 2
    exact le_of_tendsto ht (hM s)
  exact ⟨summable_of_sum_le (fun i => sq_nonneg _) key,
    Real.tsum_le_of_sum_le (fun i => sq_nonneg _) key⟩

/-- Lower semicontinuity of the Hilbert–Schmidt norm for sequences of matrix elements: if
`a n i → a' i` for every `i` and `∑_{i ∈ s} ‖a n i‖² ≤ M` for all finite `s` and all `n`, then
`∑ᵢ ‖a' i‖²` converges and is at most `M`. -/
theorem hilbertSchmidt_le_of_tendsto_atTop {τ : Type*} (a : ℕ → τ → ℂ) (a' : τ → ℂ) (M : ℝ)
    (hlim : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (a' i)))
    (hM : ∀ n (s : Finset τ), ∑ i ∈ s, ‖a n i‖ ^ 2 ≤ M) :
    Summable (fun i => ‖a' i‖ ^ 2) ∧ ∑' i, ‖a' i‖ ^ 2 ≤ M :=
  hilbertSchmidt_le_of_tendsto a a' M hlim fun s => Eventually.of_forall fun n => hM n s

omit [CompleteSpace H₁] in
/-- A bounded bilinear map whose matrix elements are limits of matrix elements with
Hilbert–Schmidt sums (eventually) at most `M` obeys the trilinear bound with constant `√M`. -/
theorem trilinear_le_of_tendsto_matrixElem {𝔫 : Type*} {l : Filter 𝔫} [l.NeBot]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (b₃ : HilbertBasis ι₃ ℂ H₃)
    (P : H₂ →L[ℂ] H₃ →L[ℂ] H₁) (a : 𝔫 → ι₁ × ι₂ × ι₃ → ℂ) (M : ℝ)
    (hlim : ∀ p : ι₁ × ι₂ × ι₃,
      Tendsto (fun n => a n p) l (𝓝 ⟪b₁ p.1, P (b₂ p.2.1) (b₃ p.2.2)⟫_ℂ))
    (hM : ∀ s : Finset (ι₁ × ι₂ × ι₃), ∀ᶠ n in l, ∑ p ∈ s, ‖a n p‖ ^ 2 ≤ M)
    (ψ : H₁) (v : H₂) (w : H₃) :
    ‖⟪ψ, P v w⟫_ℂ‖ ≤ Real.sqrt M * ‖ψ‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨hsum, hle⟩ := hilbertSchmidt_le_of_tendsto a
    (fun p : ι₁ × ι₂ × ι₃ => ⟪b₁ p.1, P (b₂ p.2.1) (b₃ p.2.2)⟫_ℂ) M hlim hM
  refine (trilinear_le_hilbertSchmidt b₁ b₂ b₃ P hsum.hasSum ψ v w).trans ?_
  have := Real.sqrt_le_sqrt hle
  gcongr

/-! ### Extension by continuity (Sec. S3: "Finiteness of `‖P‖_HS` extends the form …") -/

namespace HilbertSchmidt

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃] in
/-- The elementary amplitude `(v, w) ↦ ⟨c_j|v⟩ ⟨c_k|w⟩ c_i`; for orthonormal families its only
nonzero matrix element is the `(i, j, k)`-th one. -/
noncomputable def unitAmplitude (c₁ : ι₁ → H₁) (c₂ : ι₂ → H₂) (c₃ : ι₃ → H₃)
    (q : ι₁ × ι₂ × ι₃) : H₂ →L[ℂ] H₃ →L[ℂ] H₁ :=
  (innerSL ℂ (c₂ q.2.1)).smulRight ((innerSL ℂ (c₃ q.2.2)).smulRight (c₁ q.1))

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃] in
/-- The elementary amplitude evaluated on a pair of vectors. -/
theorem unitAmplitude_apply (c₁ : ι₁ → H₁) (c₂ : ι₂ → H₂) (c₃ : ι₃ → H₃)
    (q : ι₁ × ι₂ × ι₃) (v : H₂) (w : H₃) :
    unitAmplitude c₁ c₂ c₃ q v w = (⟪c₂ q.2.1, v⟫_ℂ * ⟪c₃ q.2.2, w⟫_ℂ) • c₁ q.1 := by
  simp [unitAmplitude, smul_smul]

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃] in
/-- Matrix elements of the elementary amplitudes in the bases from which they are built. -/
theorem inner_unitAmplitude [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (b₃ : HilbertBasis ι₃ ℂ H₃)
    (q r : ι₁ × ι₂ × ι₃) :
    ⟪b₁ r.1, unitAmplitude (fun i => b₁ i) (fun j => b₂ j) (fun k => b₃ k) q
      (b₂ r.2.1) (b₃ r.2.2)⟫_ℂ = if q = r then 1 else 0 := by
  rw [unitAmplitude_apply, inner_smul_right, orthonormal_iff_ite.mp b₁.orthonormal,
    orthonormal_iff_ite.mp b₂.orthonormal, orthonormal_iff_ite.mp b₃.orthonormal]
  obtain ⟨i, j, k⟩ := q
  obtain ⟨i', j', k'⟩ := r
  have e : (i' = i) ↔ (i = i') := eq_comm
  simp only [Prod.mk.injEq, e]
  by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> by_cases h3 : k = k' <;>
    simp [h1, h2, h3]

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃] in
/-- Matrix elements of a finite combination of elementary amplitudes. -/
theorem inner_sum_unitAmplitude [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (b₃ : HilbertBasis ι₃ ℂ H₃)
    (p : ι₁ × ι₂ × ι₃ → ℂ) (F : Finset (ι₁ × ι₂ × ι₃)) (r : ι₁ × ι₂ × ι₃) :
    ⟪b₁ r.1, (∑ q ∈ F, p q • unitAmplitude (fun i => b₁ i) (fun j => b₂ j) (fun k => b₃ k) q)
      (b₂ r.2.1) (b₃ r.2.2)⟫_ℂ = if r ∈ F then p r else 0 := by
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, inner_unitAmplitude]
  simp

omit [CompleteSpace H₁] in
/-- The operator norm of a finite combination of elementary amplitudes is at most its
Hilbert–Schmidt norm. -/
theorem norm_sum_unitAmplitude_le (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (b₃ : HilbertBasis ι₃ ℂ H₃) (p : ι₁ × ι₂ × ι₃ → ℂ) (F : Finset (ι₁ × ι₂ × ι₃)) :
    ‖∑ q ∈ F, p q • unitAmplitude (fun i => b₁ i) (fun j => b₂ j) (fun k => b₃ k) q‖
      ≤ Real.sqrt (∑ q ∈ F, ‖p q‖ ^ 2) := by
  classical
  have hHS : HasSum (fun r : ι₁ × ι₂ × ι₃ => ‖⟪b₁ r.1,
      (∑ q ∈ F, p q • unitAmplitude (fun i => b₁ i) (fun j => b₂ j) (fun k => b₃ k) q)
        (b₂ r.2.1) (b₃ r.2.2)⟫_ℂ‖ ^ 2) (∑ q ∈ F, ‖p q‖ ^ 2) := by
    have e : (fun r : ι₁ × ι₂ × ι₃ => ‖⟪b₁ r.1,
        (∑ q ∈ F, p q • unitAmplitude (fun i => b₁ i) (fun j => b₂ j) (fun k => b₃ k) q)
          (b₂ r.2.1) (b₃ r.2.2)⟫_ℂ‖ ^ 2) = fun r => if r ∈ F then ‖p r‖ ^ 2 else 0 := by
      funext r
      rw [inner_sum_unitAmplitude]
      split_ifs <;> simp
    rw [e]
    have h : HasSum (fun r : ι₁ × ι₂ × ι₃ => if r ∈ F then ‖p r‖ ^ 2 else 0)
        (∑ r ∈ F, (if r ∈ F then ‖p r‖ ^ 2 else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun r hr => by simp [hr])
    have e2 : ∑ r ∈ F, (if r ∈ F then ‖p r‖ ^ 2 else 0) = ∑ r ∈ F, ‖p r‖ ^ 2 :=
      Finset.sum_congr rfl fun r hr => by simp [hr]
    rwa [e2] at h
  exact ContinuousLinearMap.opNorm_le_bound₂ _ (Real.sqrt_nonneg _) fun v w =>
    norm_apply_le_hilbertSchmidt b₁ b₂ b₃ _ hHS v w

/-- A square-summable array of matrix elements gives a summable family of elementary
amplitudes (in operator norm). -/
theorem summable_smul_unitAmplitude (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (b₃ : HilbertBasis ι₃ ℂ H₃) (p : ι₁ × ι₂ × ι₃ → ℂ) (hp : Summable fun q => ‖p q‖ ^ 2) :
    Summable fun q => p q • unitAmplitude (fun i => b₁ i) (fun j => b₂ j) (fun k => b₃ k) q := by
  have key := summable_iff_vanishing_norm (E := H₂ →L[ℂ] H₃ →L[ℂ] H₁)
    (f := fun q => p q • unitAmplitude (fun i => b₁ i) (fun j => b₂ j) (fun k => b₃ k) q)
  refine key.mpr fun ε hε => ?_
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hp (ε ^ 2) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  refine (norm_sum_unitAmplitude_le b₁ b₂ b₃ p t).trans_lt ?_
  rw [Real.sqrt_lt' hε]
  have h := hs t ht
  rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h

end HilbertSchmidt

omit [CompleteSpace H₁] in
/-- Two bounded bilinear maps with the same matrix elements in Hilbert bases of the three legs
are equal. -/
theorem amplitude_ext_basis (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (b₃ : HilbertBasis ι₃ ℂ H₃) (P Q : H₂ →L[ℂ] H₃ →L[ℂ] H₁)
    (h : ∀ i j k, ⟪b₁ i, P (b₂ j) (b₃ k)⟫_ℂ = ⟪b₁ i, Q (b₂ j) (b₃ k)⟫_ℂ) : P = Q := by
  have hS : HasSum (fun p : ι₁ × ι₂ × ι₃ =>
      ‖⟪b₁ p.1, (P - Q) (b₂ p.2.1) (b₃ p.2.2)⟫_ℂ‖ ^ 2) 0 := by
    have e : (fun p : ι₁ × ι₂ × ι₃ => ‖⟪b₁ p.1, (P - Q) (b₂ p.2.1) (b₃ p.2.2)⟫_ℂ‖ ^ 2)
        = fun _ => 0 := by
      funext p
      simp [h]
    rw [e]
    exact hasSum_zero
  ext v w
  have h0 := norm_apply_le_hilbertSchmidt b₁ b₂ b₃ (P - Q) hS v w
  rw [Real.sqrt_zero, zero_mul, zero_mul] at h0
  have h1 : (P - Q) v w = 0 := norm_le_zero_iff.mp h0
  simpa [sub_eq_zero] using h1

/-- **Extension by continuity** (Sec. S3: "Finiteness of `‖P‖_HS` extends the form from
finite-energy insertions to all bulk states by continuity").  A square-summable array of matrix
elements `p (i, j, k)` in Hilbert bases of the three legs is the array of matrix elements
`⟨i|P(|j⟩,|k⟩)⟩` of a unique bounded bilinear map `P`. -/
theorem existsUnique_amplitude_of_summable (b₁ : HilbertBasis ι₁ ℂ H₁)
    (b₂ : HilbertBasis ι₂ ℂ H₂) (b₃ : HilbertBasis ι₃ ℂ H₃) (p : ι₁ × ι₂ × ι₃ → ℂ)
    (hp : Summable fun q => ‖p q‖ ^ 2) :
    ∃! P : H₂ →L[ℂ] H₃ →L[ℂ] H₁, ∀ i j k, ⟪b₁ i, P (b₂ j) (b₃ k)⟫_ℂ = p (i, j, k) := by
  classical
  have hsum := (summable_smul_unitAmplitude b₁ b₂ b₃ p hp).hasSum
  have hex : ∀ i j k, ⟪b₁ i, (∑' q, p q • unitAmplitude (fun i => b₁ i) (fun j => b₂ j)
      (fun k => b₃ k) q : H₂ →L[ℂ] H₃ →L[ℂ] H₁) (b₂ j) (b₃ k)⟫_ℂ = p (i, j, k) := by
    intro i j k
    have h1 := (ContinuousLinearMap.apply ℂ (H₃ →L[ℂ] H₁) (b₂ j)).hasSum hsum
    have h2 := (ContinuousLinearMap.apply ℂ H₁ (b₃ k)).hasSum h1
    have h3 := (innerSL ℂ (b₁ i)).hasSum h2
    have e : (fun q : ι₁ × ι₂ × ι₃ => (innerSL ℂ (b₁ i)) ((ContinuousLinearMap.apply ℂ H₁ (b₃ k))
        ((ContinuousLinearMap.apply ℂ (H₃ →L[ℂ] H₁) (b₂ j))
          (p q • unitAmplitude (fun i => b₁ i) (fun j => b₂ j) (fun k => b₃ k) q))))
        = fun q => if q = (i, j, k) then p (i, j, k) else 0 := by
      funext q
      have := inner_unitAmplitude b₁ b₂ b₃ q (i, j, k)
      simp only [ContinuousLinearMap.apply_apply, smul_apply, innerSL_apply_apply,
        inner_smul_right, this]
      split_ifs with hq
      · rw [hq, mul_one]
      · rw [mul_zero]
    rw [e] at h3
    exact h3.unique (hasSum_ite_eq (i, j, k) (p (i, j, k)))
  exact ⟨_, hex, fun Q hQ => amplitude_ext_basis b₁ b₂ b₃ Q _ fun i j k => by
    rw [hQ, hex]⟩

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃] in
/-- **Positivity extends by continuity** (Sec. S3: "Thus `(v, w) ↦ ⟨ψ_u|P(Θv, w)⟩` is positive
semidefinite. … Finiteness of `‖P‖_HS` extends the form from finite-energy insertions to all bulk
states by continuity").  If `P` is a bounded bilinear map, `Θ` an antiunitary reflection, and
`⟨ψ|P(Θv, v)⟩` is a nonnegative real for all finite-energy `v` (finite linear combinations of
vectors of a Hilbert basis), then it is a nonnegative real for all `v`. -/
theorem reflection_positivity_of_finite_energy (b₃ : HilbertBasis ι₃ ℂ H₃)
    (P : H₂ →L[ℂ] H₃ →L[ℂ] H₁) (Θ : H₃ →ₗᵢ⋆[ℂ] H₂) (ψ : H₁)
    (hfin : ∀ v ∈ Submodule.span ℂ (Set.range b₃),
      0 ≤ (⟪ψ, P (Θ v) v⟫_ℂ).re ∧ (⟪ψ, P (Θ v) v⟫_ℂ).im = 0) (v : H₃) :
    0 ≤ (⟪ψ, P (Θ v) v⟫_ℂ).re ∧ (⟪ψ, P (Θ v) v⟫_ℂ).im = 0 := by
  have hcont : Continuous fun v : H₃ => ⟪ψ, P (Θ v) v⟫_ℂ := by
    have h1 : Continuous fun v : H₃ => P (Θ v) v :=
      P.continuous₂.comp (Θ.continuous.prodMk continuous_id)
    exact continuous_const.inner h1
  have hclosed : IsClosed {v : H₃ | 0 ≤ (⟪ψ, P (Θ v) v⟫_ℂ).re ∧ (⟪ψ, P (Θ v) v⟫_ℂ).im = 0} := by
    have hC : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = 0} :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_eq Complex.continuous_im continuous_const)
    exact hC.preimage hcont
  have hdense : Dense (Submodule.span ℂ (Set.range b₃) : Set H₃) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr b₃.dense_span
  exact closure_minimal (fun v hv => hfin v hv) hclosed (hdense v)

/-! ### Eq. (14): the functional content of the second paragraph of Sec. S3 -/

section koebe

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Eq. (14), `‖P‖_HS ≤ ‖W‖`.**  Let `W n` be the exterior amplitudes along Koebe's iteration
(`sewing_iteration`), with `‖W 0‖² = S`.  Let `A n`, `B n`, `C n` be unitaries (the disk
automorphisms normalizing the three cap maps of the `n`-th iterate), and suppose that the matrix
elements of the normalized iterates converge to numbers `a p`.  Then `∑_p |a p|² ≤ S`. -/
theorem hilbertSchmidt_le_of_sewing_iteration {ι₁ ι₂ ι₃ : Type*} (b₁ : HilbertBasis ι₁ ℂ H)
    (b₂ : HilbertBasis ι₂ ℂ H) (b₃ : HilbertBasis ι₃ ℂ H) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (W : ℕ → H →L[ℂ] H →L[ℂ] H →L[ℂ] ℂ) (V : ℕ → H ≃ₗᵢ[ℂ] H) (κ : ℕ → ℂ)
    (h0 : W 0 Ω Ω Ω = 1) (hstep : ∀ n, SewingStep Ω (W n) (W (n + 1)) (V n) (κ n)) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W 0 (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)‖ ^ 2) S)
    (A B C : ℕ → H ≃ₗᵢ[ℂ] H) (a : ι₁ × ι₂ × ι₃ → ℂ)
    (hlim : ∀ p : ι₁ × ι₂ × ι₃, Tendsto
      (fun n => W n (A n (b₁ p.1)) (B n (b₂ p.2.1)) (C n (b₃ p.2.2))) atTop (𝓝 (a p))) :
    Summable (fun p => ‖a p‖ ^ 2) ∧ ∑' p, ‖a p‖ ^ 2 ≤ S := by
  obtain ⟨-, hW⟩ := sewing_iteration b₁ b₂ b₃ Ω hΩ W V κ h0 hstep hS
  refine hilbertSchmidt_le_of_tendsto_atTop (τ := ι₁ × ι₂ × ι₃)
    (fun n (p : ι₁ × ι₂ × ι₃) => W n (A n (b₁ p.1)) (B n (b₂ p.2.1)) (C n (b₃ p.2.2))) a S hlim
    fun n s => ?_
  obtain ⟨hn, hle⟩ := hW n
  have hn' := (hasSum_hilbertSchmidt_comp_unitary b₁ b₂ b₃ (A n) (B n) (C n) (W n)).mpr hn
  exact (sum_le_hasSum s (fun _ _ => sq_nonneg _) hn').trans hle

/-- **Eq. (14) and the bound on the amplitude.**  In the situation of
`hilbertSchmidt_le_of_sewing_iteration`, if the matrix elements of the normalized iterates
converge to the matrix elements `⟨eᵢ|P(e_j, e_k)⟩` of a bounded bilinear map `P` (the amplitude in
circular coordinates) in Hilbert bases `e₁, e₂, e₃`, then
`|⟨ψ|P(v,w)⟩| ≤ ‖W 0‖_HS ‖ψ‖ ‖v‖ ‖w‖`. -/
theorem trilinear_le_of_sewing_iteration {ι₁ ι₂ ι₃ : Type*} (b₁ : HilbertBasis ι₁ ℂ H)
    (b₂ : HilbertBasis ι₂ ℂ H) (b₃ : HilbertBasis ι₃ ℂ H) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (W : ℕ → H →L[ℂ] H →L[ℂ] H →L[ℂ] ℂ) (V : ℕ → H ≃ₗᵢ[ℂ] H) (κ : ℕ → ℂ)
    (h0 : W 0 Ω Ω Ω = 1) (hstep : ∀ n, SewingStep Ω (W n) (W (n + 1)) (V n) (κ n)) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W 0 (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)‖ ^ 2) S)
    (A B C : ℕ → H ≃ₗᵢ[ℂ] H)
    (e₁ : HilbertBasis ι₁ ℂ H) (e₂ : HilbertBasis ι₂ ℂ H) (e₃ : HilbertBasis ι₃ ℂ H)
    (P : H →L[ℂ] H →L[ℂ] H)
    (hlim : ∀ p : ι₁ × ι₂ × ι₃, Tendsto
      (fun n => W n (A n (b₁ p.1)) (B n (b₂ p.2.1)) (C n (b₃ p.2.2))) atTop
      (𝓝 ⟪e₁ p.1, P (e₂ p.2.1) (e₃ p.2.2)⟫_ℂ))
    (ψ v w : H) : ‖⟪ψ, P v w⟫_ℂ‖ ≤ Real.sqrt S * ‖ψ‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨hsum, hle⟩ := hilbertSchmidt_le_of_sewing_iteration b₁ b₂ b₃ Ω hΩ W V κ h0 hstep hS
    A B C (fun p : ι₁ × ι₂ × ι₃ => ⟪e₁ p.1, P (e₂ p.2.1) (e₃ p.2.2)⟫_ℂ) hlim
  refine (trilinear_le_hilbertSchmidt e₁ e₂ e₃ P hsum.hasSum ψ v w).trans ?_
  have := Real.sqrt_le_sqrt hle
  gcongr

/-- **Eq. (14) in the form used by the main development.**  With `‖W‖² = e^{2I⁽³⁾(1/2)}` for the
exterior amplitude in the original replica coordinates ("Sewing to the reflected exterior gives
the normalized four-point function, so `‖W‖² = e^{2I⁽³⁾(1/2)}`"), the amplitude `P` in circular
coordinates satisfies `|⟨ψ|P(v,w)⟩| ≤ e^{I⁽³⁾(1/2)} ‖ψ‖ ‖v‖ ‖w‖`. -/
theorem trilinear_le_exp_of_sewing_iteration {ι₁ ι₂ ι₃ : Type*} (b₁ : HilbertBasis ι₁ ℂ H)
    (b₂ : HilbertBasis ι₂ ℂ H) (b₃ : HilbertBasis ι₃ ℂ H) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (W : ℕ → H →L[ℂ] H →L[ℂ] H →L[ℂ] ℂ) (V : ℕ → H ≃ₗᵢ[ℂ] H) (κ : ℕ → ℂ)
    (h0 : W 0 Ω Ω Ω = 1) (hstep : ∀ n, SewingStep Ω (W n) (W (n + 1)) (V n) (κ n)) (I3 : ℝ)
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W 0 (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)‖ ^ 2)
      (Real.exp (2 * I3)))
    (A B C : ℕ → H ≃ₗᵢ[ℂ] H)
    (e₁ : HilbertBasis ι₁ ℂ H) (e₂ : HilbertBasis ι₂ ℂ H) (e₃ : HilbertBasis ι₃ ℂ H)
    (P : H →L[ℂ] H →L[ℂ] H)
    (hlim : ∀ p : ι₁ × ι₂ × ι₃, Tendsto
      (fun n => W n (A n (b₁ p.1)) (B n (b₂ p.2.1)) (C n (b₃ p.2.2))) atTop
      (𝓝 ⟪e₁ p.1, P (e₂ p.2.1) (e₃ p.2.2)⟫_ℂ))
    (ψ v w : H) : ‖⟪ψ, P v w⟫_ℂ‖ ≤ Real.exp I3 * ‖ψ‖ * ‖v‖ * ‖w‖ := by
  have h := trilinear_le_of_sewing_iteration b₁ b₂ b₃ Ω hΩ W V κ h0 hstep hS A B C e₁ e₂ e₃ P
    hlim ψ v w
  rwa [show 2 * I3 = I3 + I3 by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos I3).le] at h

/-- **Sec. S3, second paragraph, in one statement.**  In the situation of
`hilbertSchmidt_le_of_sewing_iteration` no amplitude in circular coordinates needs to be given
in advance: the limiting matrix elements `a (i, j, k)` are those of a bounded bilinear map `P`
(unique by `amplitude_ext_basis`), and `|⟨ψ|P(v,w)⟩| ≤ ‖W 0‖_HS ‖ψ‖ ‖v‖ ‖w‖`. -/
theorem exists_amplitude_of_sewing_iteration {ι₁ ι₂ ι₃ : Type*} (b₁ : HilbertBasis ι₁ ℂ H)
    (b₂ : HilbertBasis ι₂ ℂ H) (b₃ : HilbertBasis ι₃ ℂ H) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (W : ℕ → H →L[ℂ] H →L[ℂ] H →L[ℂ] ℂ) (V : ℕ → H ≃ₗᵢ[ℂ] H) (κ : ℕ → ℂ)
    (h0 : W 0 Ω Ω Ω = 1) (hstep : ∀ n, SewingStep Ω (W n) (W (n + 1)) (V n) (κ n)) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖W 0 (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)‖ ^ 2) S)
    (A B C : ℕ → H ≃ₗᵢ[ℂ] H) (a : ι₁ × ι₂ × ι₃ → ℂ)
    (hlim : ∀ p : ι₁ × ι₂ × ι₃, Tendsto
      (fun n => W n (A n (b₁ p.1)) (B n (b₂ p.2.1)) (C n (b₃ p.2.2))) atTop (𝓝 (a p)))
    (e₁ : HilbertBasis ι₁ ℂ H) (e₂ : HilbertBasis ι₂ ℂ H) (e₃ : HilbertBasis ι₃ ℂ H) :
    ∃ P : H →L[ℂ] H →L[ℂ] H, (∀ i j k, ⟪e₁ i, P (e₂ j) (e₃ k)⟫_ℂ = a (i, j, k)) ∧
      ∀ ψ v w : H, ‖⟪ψ, P v w⟫_ℂ‖ ≤ Real.sqrt S * ‖ψ‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨hsum, hle⟩ := hilbertSchmidt_le_of_sewing_iteration b₁ b₂ b₃ Ω hΩ W V κ h0 hstep hS
    A B C a hlim
  obtain ⟨P, hP, -⟩ := existsUnique_amplitude_of_summable e₁ e₂ e₃ a hsum
  refine ⟨P, hP, fun ψ v w => ?_⟩
  have hHS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖⟪e₁ p.1, P (e₂ p.2.1) (e₃ p.2.2)⟫_ℂ‖ ^ 2)
      (∑' p, ‖a p‖ ^ 2) := by
    have e : (fun p : ι₁ × ι₂ × ι₃ => ‖⟪e₁ p.1, P (e₂ p.2.1) (e₃ p.2.2)⟫_ℂ‖ ^ 2)
        = fun p => ‖a p‖ ^ 2 := funext fun p => by rw [hP]
    rw [e]
    exact hsum.hasSum
  refine (trilinear_le_hilbertSchmidt e₁ e₂ e₃ P hHS ψ v w).trans ?_
  have := Real.sqrt_le_sqrt hle
  gcongr

end koebe

/-! ### Contraction of the legs (Sec. S4: `(s_*/s)^D`) -/

omit [InnerProductSpace ℂ H₂] [InnerProductSpace ℂ H₃] [CompleteSpace H₂] [CompleteSpace H₃] in
/-- **Contracting the legs preserves the trilinear bound** (Sec. S4: "shrinking each circular cap
from `s` to `s_*` acts on that leg by `(s_*/s)^D`, a contraction that preserves the vacuum.  Thus
the norm of the trilinear amplitude for these smaller disks is also bounded by `e^{I⁽³⁾(1/2)}`").
If `|⟨ψ|P(v,w)⟩| ≤ N ‖ψ‖ ‖v‖ ‖w‖` and `c₁, c₂, c₃` are contractions, then
`P'(v,w) = c₁†(P(c₂ v, c₃ w))` obeys the same bound.

`P`, `c₂`, `c₃` may be arbitrary (not necessarily linear) maps, and `0 ≤ N` is not needed. -/
theorem trilinear_bound_contract (P : H₂ → H₃ → H₁) (N : ℝ)
    (hP : ∀ ψ v w, ‖⟪ψ, P v w⟫_ℂ‖ ≤ N * ‖ψ‖ * ‖v‖ * ‖w‖)
    (c₁ : H₁ →L[ℂ] H₁) (c₂ : H₂ → H₂) (c₃ : H₃ → H₃)
    (h₁ : ∀ x, ‖c₁ x‖ ≤ ‖x‖) (h₂ : ∀ x, ‖c₂ x‖ ≤ ‖x‖) (h₃ : ∀ x, ‖c₃ x‖ ≤ ‖x‖)
    (ψ : H₁) (v : H₂) (w : H₃) :
    ‖⟪ψ, ContinuousLinearMap.adjoint c₁ (P (c₂ v) (c₃ w))⟫_ℂ‖ ≤ N * ‖ψ‖ * ‖v‖ * ‖w‖ := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h := hP (c₁ ψ) (c₂ v) (c₃ w)
  rcases le_or_gt 0 N with hN | hN
  · refine h.trans ?_
    have := h₁ ψ
    have := h₂ v
    have := h₃ w
    gcongr
  · have h0 : N * ‖c₁ ψ‖ * ‖c₂ v‖ * ‖c₃ w‖ ≤ 0 := by
      have : 0 ≤ ‖c₁ ψ‖ * ‖c₂ v‖ * ‖c₃ w‖ := by positivity
      nlinarith
    have h1 : 0 ≤ N * ‖ψ‖ * ‖v‖ * ‖w‖ := (norm_nonneg _).trans (hP ψ v w)
    linarith

/-- The amplitude with contracted legs, `P'(v, w) = c₁†(P(c₂ v, c₃ w))`, as a bilinear map. -/
noncomputable def contractLegs (P : H₂ →ₗ[ℂ] H₃ →ₗ[ℂ] H₁) (c₁ : H₁ →L[ℂ] H₁)
    (c₂ : H₂ →L[ℂ] H₂) (c₃ : H₃ →L[ℂ] H₃) : H₂ →ₗ[ℂ] H₃ →ₗ[ℂ] H₁ :=
  (P.compl₁₂ (c₂ : H₂ →ₗ[ℂ] H₂) (c₃ : H₃ →ₗ[ℂ] H₃)).compr₂
    (ContinuousLinearMap.adjoint c₁ : H₁ →ₗ[ℂ] H₁)

omit [CompleteSpace H₂] [CompleteSpace H₃] in
@[simp]
theorem contractLegs_apply (P : H₂ →ₗ[ℂ] H₃ →ₗ[ℂ] H₁) (c₁ : H₁ →L[ℂ] H₁)
    (c₂ : H₂ →L[ℂ] H₂) (c₃ : H₃ →L[ℂ] H₃) (v : H₂) (w : H₃) :
    contractLegs P c₁ c₂ c₃ v w = ContinuousLinearMap.adjoint c₁ (P (c₂ v) (c₃ w)) := rfl

omit [CompleteSpace H₂] [CompleteSpace H₃] in
/-- The amplitude with contracted legs obeys the same trilinear bound. -/
theorem contractLegs_bound (P : H₂ →ₗ[ℂ] H₃ →ₗ[ℂ] H₁) (N : ℝ)
    (hP : ∀ ψ v w, ‖⟪ψ, P v w⟫_ℂ‖ ≤ N * ‖ψ‖ * ‖v‖ * ‖w‖)
    (c₁ : H₁ →L[ℂ] H₁) (c₂ : H₂ →L[ℂ] H₂) (c₃ : H₃ →L[ℂ] H₃)
    (h₁ : ∀ x, ‖c₁ x‖ ≤ ‖x‖) (h₂ : ∀ x, ‖c₂ x‖ ≤ ‖x‖) (h₃ : ∀ x, ‖c₃ x‖ ≤ ‖x‖)
    (ψ : H₁) (v : H₂) (w : H₃) :
    ‖⟪ψ, contractLegs P c₁ c₂ c₃ v w⟫_ℂ‖ ≤ N * ‖ψ‖ * ‖v‖ * ‖w‖ :=
  trilinear_bound_contract (fun v w => P v w) N hP c₁ c₂ c₃ h₁ h₂ h₃ ψ v w

omit [CompleteSpace H₂] [CompleteSpace H₃] in
/-- Contractions that preserve the vacuum preserve the normalization `P(|0⟩,|0⟩) = |0⟩`. -/
theorem contractLegs_vacuum (P : H₂ →ₗ[ℂ] H₃ →ₗ[ℂ] H₁) (c₁ : H₁ →L[ℂ] H₁)
    (c₂ : H₂ →L[ℂ] H₂) (c₃ : H₃ →L[ℂ] H₃) (Ω₁ : H₁) (Ω₂ : H₂) (Ω₃ : H₃)
    (hP : P Ω₂ Ω₃ = Ω₁) (h₁ : ContinuousLinearMap.adjoint c₁ Ω₁ = Ω₁) (h₂ : c₂ Ω₂ = Ω₂)
    (h₃ : c₃ Ω₃ = Ω₃) : contractLegs P c₁ c₂ c₃ Ω₂ Ω₃ = Ω₁ := by
  rw [contractLegs_apply, h₂, h₃, hP, h₁]

/-- **Contracting the legs does not increase the Hilbert–Schmidt norm** ("This composes each leg
with a radial contraction, so the sewing norm can only decrease").  If `‖P‖_HS² = S` and
`c₁, c₂, c₃` are contractions, then the squared matrix elements of
`P'(v,w) = c₁†(P(c₂ v, c₃ w))` are summable with sum `S' ≤ S`. -/
theorem hilbertSchmidt_contract (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (b₃ : HilbertBasis ι₃ ℂ H₃) (P : H₂ →L[ℂ] H₃ →L[ℂ] H₁)
    (c₁ : H₁ →L[ℂ] H₁) (c₂ : H₂ →L[ℂ] H₂) (c₃ : H₃ →L[ℂ] H₃)
    (h₁ : ∀ x, ‖c₁ x‖ ≤ ‖x‖) (h₂ : ∀ x, ‖c₂ x‖ ≤ ‖x‖) (h₃ : ∀ x, ‖c₃ x‖ ≤ ‖x‖) {S : ℝ}
    (hS : HasSum (fun p : ι₁ × ι₂ × ι₃ => ‖⟪b₁ p.1, P (b₂ p.2.1) (b₃ p.2.2)⟫_ℂ‖ ^ 2) S) :
    ∃ S', S' ≤ S ∧ HasSum (fun p : ι₁ × ι₂ × ι₃ =>
      ‖⟪b₁ p.1, ContinuousLinearMap.adjoint c₁ (P (c₂ (b₂ p.2.1)) (c₃ (b₃ p.2.2)))⟫_ℂ‖ ^ 2) S' := by
  -- third leg
  obtain ⟨S₃, hS₃, hsum₃⟩ : ∃ S₃, S₃ ≤ S ∧ HasSum (fun p : ι₁ × ι₂ × ι₃ =>
      ‖⟪b₁ p.1, P (b₂ p.2.1) (c₃ (b₃ p.2.2))⟫_ℂ‖ ^ 2) S₃ := by
    have h0 : HasSum (fun r : (ι₁ × ι₂) × ι₃ =>
        ‖braComp (b₁ r.1.1) (P (b₂ r.1.2)) (b₃ r.2)‖ ^ 2) S :=
      hasSum_of_reindex (Equiv.prodAssoc ι₁ ι₂ ι₃) hS fun _ => rfl
    obtain ⟨S', hS', h'⟩ := exists_hasSum_leg_le b₃
      (fun q : ι₁ × ι₂ => braComp (b₁ q.1) (P (b₂ q.2)))
      (fun q : ι₁ × ι₂ => braComp (b₁ q.1) (P (b₂ q.2)) ∘L c₃)
      (fun q => norm_comp_le_of_contraction _ c₃ h₃) h0
    exact ⟨S', hS', hasSum_of_reindex (Equiv.prodAssoc ι₁ ι₂ ι₃).symm h' fun _ => rfl⟩
  -- second leg
  obtain ⟨S₂, hS₂, hsum₂⟩ : ∃ S₂, S₂ ≤ S₃ ∧ HasSum (fun p : ι₁ × ι₂ × ι₃ =>
      ‖⟪b₁ p.1, P (c₂ (b₂ p.2.1)) (c₃ (b₃ p.2.2))⟫_ℂ‖ ^ 2) S₂ := by
    have h0 : HasSum (fun r : (ι₁ × ι₃) × ι₂ =>
        ‖braComp (b₁ r.1.1) (P.flip (c₃ (b₃ r.1.2))) (b₂ r.2)‖ ^ 2) S₃ :=
      hasSum_of_reindex (middleEquiv ι₁ ι₂ ι₃) hsum₃ fun _ => rfl
    obtain ⟨S', hS', h'⟩ := exists_hasSum_leg_le b₂
      (fun q : ι₁ × ι₃ => braComp (b₁ q.1) (P.flip (c₃ (b₃ q.2))))
      (fun q : ι₁ × ι₃ => braComp (b₁ q.1) (P.flip (c₃ (b₃ q.2))) ∘L c₂)
      (fun q => norm_comp_le_of_contraction _ c₂ h₂) h0
    exact ⟨S', hS', hasSum_of_reindex (middleEquiv ι₁ ι₂ ι₃).symm h' fun _ => rfl⟩
  -- first (outgoing) leg
  have hc₁ : ∀ y, ‖ContinuousLinearMap.adjoint c₁ y‖ ≤ ‖y‖ := by
    intro y
    have h1 : ‖ContinuousLinearMap.adjoint c₁‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simpa using h₁)
    calc ‖ContinuousLinearMap.adjoint c₁ y‖ ≤ ‖ContinuousLinearMap.adjoint c₁‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖y‖ := one_mul _
  have hQ := (hasSum_matrixElem_iff b₁ (fun j => c₂ (b₂ j)) (fun k => c₃ (b₃ k))
    (fun x y => P x y)).mp hsum₂
  have hle : ∀ q : ι₂ × ι₃, ‖ContinuousLinearMap.adjoint c₁ (P (c₂ (b₂ q.1)) (c₃ (b₃ q.2)))‖ ^ 2
      ≤ ‖P (c₂ (b₂ q.1)) (c₃ (b₃ q.2))‖ ^ 2 := fun q =>
    pow_le_pow_left₀ (norm_nonneg _) (hc₁ _) 2
  have hsum₁ : Summable fun q : ι₂ × ι₃ =>
      ‖ContinuousLinearMap.adjoint c₁ (P (c₂ (b₂ q.1)) (c₃ (b₃ q.2)))‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun q => sq_nonneg _) hle hQ.summable
  refine ⟨_, (hasSum_le hle hsum₁.hasSum hQ).trans (hS₂.trans hS₃), ?_⟩
  exact (hasSum_matrixElem_iff b₁ (fun j => c₂ (b₂ j)) (fun k => c₃ (b₃ k))
    (fun x y => ContinuousLinearMap.adjoint c₁ (P x y))).mpr hsum₁.hasSum

end ImpurityBound

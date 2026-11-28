import Mathlib
import ImpurityBound.Core.LowTemperature

/-!
# A trivial model: consistency of the hypotheses (module W5)

The theorems of this development are statements about arbitrary inhabitants of the three
hypothesis structures `BulkCFT`, `BoundaryFlow`, `TwistData` of `ImpurityBound.Core.Setup`, which
encode the physical inputs of the paper
*Bulk Entanglement Bounds Quantum Impurity Entropy from Below*.  This file constructs explicit
inhabitants, proving that these hypotheses are **jointly satisfiable** (the development is not
vacuous), and uses them to formalize one sentence of the paper.

## The model

* `trivialBulk : BulkCFT` — the trivial bulk theory: `c = 0`, state space `H = ℂ` spanned by the
  vacuum, `I⁽³⁾(1/2) = 0`, three-holed-sphere amplitude `P v w = v w`, reflection `Θ = conj`,
  disk automorphism `U = 1`.  (The gap condition `gap_le` holds because there is no state other
  than the vacuum.)
* `decoupledImpurity K ε : BoundaryFlow trivialBulk` — a decoupled impurity with finitely many
  levels `ε : K → ℝ` at each end of the strip.  The closed-channel state is the positive number
  `ψt β u = ∑ₖ e^{-βεₖ}`, the strip spectrum is `ε j + ε k` on `K × K`, and Eq. (6) reads
  `Tr e^{-βH_BB} = (∑ₖ e^{-βεₖ})²`.  Every field is proved directly: the thermal g-theorem
  (`g_theorem`) is the concavity of `T ↦ -T log ∑ₖ e^{-εₖ/T}` (`freeEnergy_concaveOn`: `log Z` is
  convex in `β`, perspective construction), the pressure vanishes so the quantum energy
  inequality (11) holds with `τ₊ = τ₋ = 0` and `c = 0`, reflection positivity is
  `⟨ψ|P(Θv, v)⟩ = z_B |v|² ≥ 0`, and Möbius covariance (S2) is `0 = λ · 0`.
* `trivialTwist : TwistData trivialBulk` — `I⁽³⁾(x) = 0`, with `e^{2I⁽³⁾(x)} = 1 · x⁰`.

None of the three constructions depends on any theorem of `ImpurityBound.Core.*`; the import of
`Core.LowTemperature` is only needed for the *definition* `BoundaryFlow.s0` of the residual
entropy.  All statements below are likewise proved directly from the definitions.

## Statements of the paper formalized here

* Eq. (8) in the model: `sB_decoupled` — the boundary entropy `s_B(T) = -F_B'(T)` of the
  decoupled impurity is its Gibbs entropy; `zB_decoupled` — `z_B(β) = ∑ₖ e^{-βεₖ}`.
* Eq. (1) in the model: `eq1_decoupled` — `s_B(T) = ½ [S_BB(L,T) - (πc/3) L T]` holds exactly
  for every `L` (`SBB_decoupled`: the strip entropy is twice the impurity entropy).
* Eq. (3) in the model: `main_bound_decoupled` — the main bound reads `0 ≤ S`; it is saturated
  (`s0_eq_bound_of_unique_ground_state`), so `s_B(0) ≥ -I⁽³⁾(1/2) - c` cannot be improved for
  this bulk theory.
* "A constant shift of the boundary energy drops out of `s_B`" (after Eq. (8)):
  `gibbsEntropy_sub_const`.
* Residual entropy: `s0_decoupled` — `s_B(0) = log (ground-state degeneracy)`;
  `tendsto_sB_decoupled_atTop` — `s_B(T) → log |K|` as `T → ∞`.
* **"The loss can be arbitrarily large in the same bulk theory, since even a decoupled impurity
  with a unique ground state can have arbitrarily many levels below `T₀`"** (after Eq. (4)):
  `entropy_loss_unbounded`, and the more precise `entropy_loss_unbounded_at` (for *every* fixed
  temperature `T₀ > 0` and excitation energy `Δ > 0`, the impurity `excitedLevels n Δ` with a
  unique ground state and `n` levels at energy `Δ` has `s_B(0) = 0` and
  `s_B(T₀) ≥ log (1 + n e^{-Δ/T₀})`, which is unbounded in `n`).

## Deviations from the blueprint

* `entropy_loss_unbounded` binds the instances explicitly:
  `∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (ε : K → ℝ) (T₀ : ℝ), …` (the blueprint's
  `∃ (K) (ε) (T₀ : ℝ), …` does not typecheck without them).
* `zB_decoupled` keeps the hypothesis `0 < β` of the blueprint although it is not needed
  (`zB_decoupled_eq` is the statement without it).
-/

open scoped InnerProductSpace ContDiff ComplexConjugate
open Real Filter Topology MeasureTheory

namespace ImpurityBound.Model

/-! ### Concavity of the free energy of an honest trace -/

/-- The perspective construction in one variable: if `g` is convex on `(0, ∞)` then so is
`T ↦ T g(1/T)`. -/
theorem convexOn_mul_comp_inv {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ioi 0) g) :
    ConvexOn ℝ (Set.Ioi 0) (fun T => T * g (1 / T)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have hTpos : 0 < a * x + b * y := by
    have := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
    simpa [smul_eq_mul] using this
  simp only [smul_eq_mul]
  set T := a * x + b * y with hT
  have h1 : (a * x / T) • (1 / x) + (b * y / T) • (1 / y) = 1 / T := by
    simp only [smul_eq_mul]
    field_simp
    linarith
  have hc := hg.2 (Set.mem_Ioi.2 (one_div_pos.2 hx')) (Set.mem_Ioi.2 (one_div_pos.2 hy'))
    (by positivity : 0 ≤ a * x / T) (by positivity : 0 ≤ b * y / T)
    (by rw [← add_div]; exact div_self hTpos.ne')
  rw [h1] at hc
  calc T * g (1 / T) ≤ T * ((a * x / T) • g (1 / x) + (b * y / T) • g (1 / y)) :=
        mul_le_mul_of_nonneg_left hc hTpos.le
    _ = a * (x * g (1 / x)) + b * (y * g (1 / y)) := by
        simp only [smul_eq_mul]
        field_simp

/-- The free energy `F(T) = -T log Tr e^{-H/T}` of an honest trace is concave in `T`
(`log Z` is convex in `β`; perspective construction). -/
theorem freeEnergy_concaveOn {κ : Type*} [Nonempty κ] {E : κ → ℝ}
    (hS : ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E n)))) :
    ConcaveOn ℝ (Set.Ioi 0) (fun T => -T * Real.log (laplaceSum 1 E (1 / T))) := by
  have h := (convexOn_mul_comp_inv (convexOn_log_laplaceSum DiscreteLaplace.one_weight_nonneg
    (DiscreteLaplace.one_weight_summable hS) DiscreteLaplace.one_weight_pos)).neg
  have e : (fun T : ℝ => -T * Real.log (laplaceSum 1 E (1 / T)))
      = -(fun T : ℝ => T * Real.log (laplaceSum 1 E (1 / T))) := by
    funext T
    simp [neg_mul]
  rw [e]
  exact h

/-! ### The trivial bulk theory -/

/-- The Hilbert basis of the one-dimensional space `ℂ` consisting of the vector `1`. -/
noncomputable def unitBasis : HilbertBasis Unit ℂ ℂ :=
  (OrthonormalBasis.singleton Unit ℂ).toHilbertBasis

/-- The single basis vector is `1 ∈ ℂ`. -/
@[simp] theorem unitBasis_apply (i : Unit) : unitBasis i = 1 := by
  rw [unitBasis, OrthonormalBasis.coe_toHilbertBasis, OrthonormalBasis.singleton_apply]

/-- With all scaling dimensions zero, `e^{-sD}` is the identity. -/
theorem expNegD_zero_dim {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (s : ℝ) :
    expNegD b (fun _ => (0 : ℝ)) s = ContinuousLinearMap.id ℂ H := by
  simp [expNegD, diagOp_one]

/-- Complex conjugation as an antilinear isometry of `ℂ`. -/
noncomputable def conjIsometry : ℂ →ₗᵢ⋆[ℂ] ℂ where
  toFun := conj
  map_add' := map_add _
  map_smul' := by
    intro c z
    simp
  norm_map' := by
    intro z
    simp

/-- `conjIsometry` acts as complex conjugation. -/
@[simp] theorem conjIsometry_apply (z : ℂ) : conjIsometry z = conj z := rfl

/-- The trivial bulk theory: `c = 0`, `H = ℂ`, one state (the vacuum), `I⁽³⁾ = 0`,
`P v w = v * w`, `Θ = conj`, `U = 1`. -/
noncomputable def trivialBulk : BulkCFT where
  c := 0
  c_nonneg := le_rfl
  ι := Unit
  H := ℂ
  basis := unitBasis
  Δ := fun _ => 0
  vac := ()
  Δ_vac := rfl
  gap := 1
  gap_pos := one_pos
  gap_le := fun i hi => absurd (Subsingleton.elim i ()) hi
  I3 := 0
  Θ := conjIsometry
  Θ_vac := by simp
  P := LinearMap.mul ℂ ℂ
  P_bound := by
    intro ψ v w
    simp only [LinearMap.mul_apply', RCLike.inner_apply, norm_mul, RCLike.norm_conj,
      Real.exp_zero, one_mul]
    exact le_of_eq (by ring)
  U := LinearIsometryEquiv.refl ℂ ℂ
  U_vac := rfl
  P_vac := by
    intro v
    rw [expNegD_zero_dim, expNegD_zero_dim]
    simp

/-- The trivial bulk theory has central charge `0`. -/
@[simp] theorem trivialBulk_c : trivialBulk.c = 0 := rfl

/-- The trivial bulk theory has `I⁽³⁾(1/2) = 0`. -/
@[simp] theorem trivialBulk_I3 : trivialBulk.I3 = 0 := rfl

/-- The (vacuously satisfied) gap of the trivial bulk theory is normalised to `1`. -/
@[simp] theorem trivialBulk_gap : trivialBulk.gap = 1 := rfl

/-! ### A decoupled impurity -/

section Impurity

variable {K : Type} [Fintype K]

/-- The partition function `∑ₖ e^{-β εₖ}` of an isolated impurity with levels `ε`. -/
noncomputable def impurityZ (ε : K → ℝ) (β : ℝ) : ℝ := ∑ k, Real.exp (-(β * ε k))

/-- The impurity partition function is positive. -/
theorem impurityZ_pos [Nonempty K] (ε : K → ℝ) (β : ℝ) : 0 < impurityZ ε β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- A finite spectrum has a finite Gibbs trace. -/
theorem impurity_summable (ε : K → ℝ) :
    ∀ β : ℝ, 0 < β → Summable (fun k => Real.exp (-(β * ε k))) :=
  fun _ _ => Summable.of_finite

/-- For a finite spectrum the unweighted partition sum of `DiscreteLaplace` is `impurityZ`. -/
theorem laplaceSum_one_fintype (ε : K → ℝ) (β : ℝ) : laplaceSum 1 ε β = impurityZ ε β := by
  rw [laplaceSum_one, tsum_fintype, impurityZ]

/-- For a finite spectrum the first moment sum is the finite sum `∑ₖ εₖ e^{-βεₖ}`. -/
theorem laplaceMoment_one_fintype (ε : K → ℝ) (β : ℝ) :
    laplaceMoment 1 ε 1 β = ∑ k, ε k * Real.exp (-(β * ε k)) := by
  simp [laplaceMoment, tsum_fintype]

/-- The strip partition function of two decoupled ends is the square of the single-end one. -/
theorem tsum_prod_exp (ε : K → ℝ) (β : ℝ) :
    ∑' n : K × K, Real.exp (-(β * (ε n.1 + ε n.2))) = impurityZ ε β ^ 2 := by
  rw [tsum_fintype, Fintype.sum_prod_type, sq, impurityZ, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- The vacuum amplitude of the closed-channel state `∑ₖ e^{-βεₖ} · 1 ∈ ℂ`. -/
theorem vacuum_amplitude [Nonempty K] (ε : K → ℝ) (β : ℝ) :
    ‖⟪unitBasis (), (impurityZ ε β : ℂ)⟫_ℂ‖ = impurityZ ε β := by
  rw [unitBasis_apply]
  simp [abs_of_pos (impurityZ_pos ε β)]

/-- The impurity partition function is differentiable in `β`. -/
theorem differentiable_impurityZ (ε : K → ℝ) : Differentiable ℝ (impurityZ ε) := by
  unfold impurityZ
  fun_prop

/-- A decoupled impurity with finitely many levels `ε : K → ℝ` at each end of the strip:
`ψt β u = ∑ₖ e^{-β εₖ}` (a positive number), strip spectrum `ε j + ε k` on `K × K`. -/
noncomputable def decoupledImpurity (K : Type) [Fintype K] [Nonempty K] (ε : K → ℝ) :
    BoundaryFlow trivialBulk where
  ψt := fun β _ => Complex.ofReal (impurityZ ε β)
  ψt_semigroup := by
    intro β u s _ _ _
    change (impurityZ ε β : ℂ)
      = expNegD unitBasis (fun _ => (0 : ℝ)) (π * s) (impurityZ ε β : ℂ)
    rw [expNegD_zero_dim]
    rfl
  κ := fun _ => K × K
  κ_nonempty := fun _ => inferInstance
  E := fun _ n => ε n.1 + ε n.2
  summable_gibbs := fun _ _ _ _ => Summable.of_finite
  open_closed := by
    intro L β _ _
    change ∑' n : K × K, Real.exp (-(β * (ε n.1 + ε n.2)))
      = Real.exp (π * 0 * L / (6 * β)) * ‖(impurityZ ε β : ℂ)‖ ^ 2
    rw [tsum_prod_exp]
    simp [abs_of_pos (impurityZ_pos ε β)]
  zB_differentiable := by
    intro β _
    change DifferentiableAt ℝ (fun b : ℝ => ‖⟪unitBasis (), (impurityZ ε b : ℂ)⟫_ℂ‖) β
    simp only [vacuum_amplitude]
    exact (differentiable_impurityZ ε).differentiableAt
  g_theorem := by
    change ConcaveOn ℝ (Set.Ioi 0)
      (fun T : ℝ => -T * Real.log ‖⟪unitBasis (), (impurityZ ε (1 / T) : ℂ)⟫_ℂ‖)
    simp only [vacuum_amplitude]
    simp only [← laplaceSum_one_fintype]
    exact freeEnergy_concaveOn (impurity_summable ε)
  qei := by
    intro L β _ _
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · simp
    · intro φ _ _
      change -((0 : ℝ) / (12 * π)) * ∫ x, deriv φ x ^ 2 ≤ 0 * ∫ x, φ x ^ 2
      simp
    · intro φ _ _
      change -((0 : ℝ) / (12 * π)) * ∫ x, deriv φ x ^ 2 ≤ 0 * ∫ x, φ x ^ 2
      simp
  rp := by
    intro β u _ _ (v : ℂ)
    change 0 ≤ (⟪(impurityZ ε β : ℂ), conj v * v⟫_ℂ).re
      ∧ (⟪(impurityZ ε β : ℂ), conj v * v⟫_ℂ).im = 0
    have h : ⟪(impurityZ ε β : ℂ), conj v * v⟫_ℂ
        = ((Complex.normSq v * impurityZ ε β : ℝ) : ℂ) := by
      rw [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.normSq_eq_conj_mul_self]
      push_cast
      ring
    rw [h, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_nonneg (Complex.normSq_nonneg v) (impurityZ_pos ε β).le, rfl⟩
  mobius := by
    intro β u _ _
    change HasSum (fun i : Unit => (0 : ℝ) * _) (Geometry.lamStar * ∑' i : Unit, (0 : ℝ) * _)
    simp only [zero_mul, tsum_zero, mul_zero]
    exact hasSum_zero

end Impurity

/-- The trivial replica data: `I⁽³⁾(x) = 0`, the expansion of `e^{2I⁽³⁾(x)} = 1` has the single
term `1 · x⁰`. -/
noncomputable def trivialTwist : TwistData trivialBulk where
  I3fun := fun _ => 0
  I3fun_half := rfl
  σ := Unit
  coeff := fun _ => 1
  expo := fun _ => 0
  coeff_nonneg := fun _ => zero_le_one
  expansion := by
    intro x _ _
    simp
  crossing := by
    intro x _ _
    change (0 : ℝ) - 0 = 2 * 0 / 9 * Real.log (x / (1 - x))
    simp

/-! ### Thermodynamics of the decoupled impurity -/

section Thermodynamics

variable {K : Type} [Fintype K]

/-- The Gibbs entropy of a finite spectrum, written with finite sums. -/
theorem gibbsEntropy_fintype (ε : K → ℝ) (β : ℝ) :
    gibbsEntropy ε β = Real.log (∑ k, Real.exp (-(β * ε k)))
      + β * (∑ k, ε k * Real.exp (-(β * ε k))) / ∑ k, Real.exp (-(β * ε k)) := by
  rw [gibbsEntropy, laplaceSum_one_fintype, laplaceMoment_one_fintype]
  rfl

/-- "A constant shift of the boundary energy drops out of `s_B`." -/
theorem gibbsEntropy_sub_const [Nonempty K] (ε : K → ℝ) (e β : ℝ) :
    gibbsEntropy (fun k => ε k - e) β = gibbsEntropy ε β := by
  have hZpos : 0 < ∑ k, Real.exp (-(β * ε k)) := impurityZ_pos ε β
  have hZ : ∑ k, Real.exp (-(β * (ε k - e)))
      = Real.exp (β * e) * ∑ k, Real.exp (-(β * ε k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hM : ∑ k, (ε k - e) * Real.exp (-(β * (ε k - e)))
      = Real.exp (β * e) * (∑ k, ε k * Real.exp (-(β * ε k))
          - e * ∑ k, Real.exp (-(β * ε k))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Real.exp (-(β * (ε k - e))) = Real.exp (β * e) * Real.exp (-(β * ε k)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [this]
    ring
  rw [gibbsEntropy_fintype, gibbsEntropy_fintype, hZ, hM,
    Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  field_simp
  ring

/-- The Gibbs entropy of a finite spectrum is continuous in `β` (on all of `ℝ`). -/
theorem continuous_gibbsEntropy [Nonempty K] (ε : K → ℝ) : Continuous (gibbsEntropy ε) := by
  have e : gibbsEntropy ε = fun β => Real.log (∑ k, Real.exp (-(β * ε k)))
      + β * (∑ k, ε k * Real.exp (-(β * ε k))) / ∑ k, Real.exp (-(β * ε k)) :=
    funext (gibbsEntropy_fintype ε)
  have hpos : ∀ β : ℝ, (∑ k, Real.exp (-(β * ε k))) ≠ 0 := fun β => (impurityZ_pos ε β).ne'
  rw [e]
  have hZc : Continuous fun β : ℝ => ∑ k, Real.exp (-(β * ε k)) :=
    continuous_finsetSum _ fun k _ => by fun_prop
  have hMc : Continuous fun β : ℝ => ∑ k, ε k * Real.exp (-(β * ε k)) :=
    continuous_finsetSum _ fun k _ => by fun_prop
  exact (hZc.log hpos).add ((continuous_id.mul hMc).div hZc hpos)

/-- At infinite temperature all levels are equally populated: `S = log (number of levels)`. -/
theorem gibbsEntropy_zero (ε : K → ℝ) : gibbsEntropy ε 0 = Real.log (Fintype.card K) := by
  rw [gibbsEntropy_fintype]
  simp

/-- The ground-state energy `min ε` of a finite spectrum. -/
noncomputable def groundEnergy [Nonempty K] (ε : K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty ε

/-- Every level lies at or above the ground-state energy. -/
theorem groundEnergy_le [Nonempty K] (ε : K → ℝ) (k : K) : groundEnergy ε ≤ ε k :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- The ground-state energy is attained. -/
theorem exists_eq_groundEnergy [Nonempty K] (ε : K → ℝ) : ∃ k, ε k = groundEnergy ε := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ε
  exact ⟨k, hk.symm⟩

open Classical in
/-- The ground-state degeneracy: the number of levels at the ground-state energy. -/
noncomputable def groundDegeneracy [Nonempty K] (ε : K → ℝ) : ℕ :=
  (Finset.univ.filter fun k => ε k = groundEnergy ε).card

/-- There is at least one ground state. -/
theorem groundDegeneracy_pos [Nonempty K] (ε : K → ℝ) : 0 < groundDegeneracy ε := by
  classical
  obtain ⟨k, hk⟩ := exists_eq_groundEnergy ε
  exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩

/-- At zero temperature the Gibbs entropy of a finite spectrum tends to the logarithm of the
ground-state degeneracy. -/
theorem tendsto_gibbsEntropy_atTop [Nonempty K] (ε : K → ℝ) :
    Tendsto (gibbsEntropy ε) atTop (𝓝 (Real.log (groundDegeneracy ε))) := by
  classical
  set e₀ := groundEnergy ε with he₀
  have hshift : gibbsEntropy ε = gibbsEntropy (fun k => ε k - e₀) := by
    funext β
    exact (gibbsEntropy_sub_const ε e₀ β).symm
  rw [hshift]
  have hgap : ∀ k, ε k ≠ e₀ → 0 < ε k - e₀ := fun k hk =>
    sub_pos.2 (lt_of_le_of_ne (groundEnergy_le ε k) (Ne.symm hk))
  have hterm : ∀ k, Tendsto (fun β : ℝ => Real.exp (-(β * (ε k - e₀)))) atTop
      (𝓝 (if ε k = e₀ then 1 else 0)) := by
    intro k
    by_cases hk : ε k = e₀
    · simp [hk]
    · rw [ite_eq_right_iff.2 (fun h => absurd h hk)]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (hgap k hk))
  have hterm' : ∀ k, Tendsto (fun β : ℝ => β * ((ε k - e₀) * Real.exp (-(β * (ε k - e₀)))))
      atTop (𝓝 0) := by
    intro k
    by_cases hk : ε k = e₀
    · simp [hk]
    · have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.atTop_mul_const (hgap k hk))
      refine h.congr fun β => ?_
      simp only [Function.comp_apply, id_eq, pow_one]
      ring
  have hZ : Tendsto (fun β : ℝ => ∑ k, Real.exp (-(β * (ε k - e₀)))) atTop
      (𝓝 (groundDegeneracy ε : ℝ)) := by
    have h := tendsto_finsetSum Finset.univ (fun k _ => hterm k)
    rw [Finset.sum_boole] at h
    exact h
  have hM : Tendsto (fun β : ℝ => β * ∑ k, (ε k - e₀) * Real.exp (-(β * (ε k - e₀)))) atTop
      (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun k _ => hterm' k)
    simp only [Finset.sum_const_zero] at h
    refine h.congr fun β => ?_
    rw [Finset.mul_sum]
  have hg : (groundDegeneracy ε : ℝ) ≠ 0 := by
    exact_mod_cast (groundDegeneracy_pos ε).ne'
  have h := (hZ.log hg).add (hM.div hZ hg)
  simp only [zero_div, add_zero] at h
  refine h.congr fun β => ?_
  rw [gibbsEntropy_fintype]
  rfl

variable [Nonempty K] (ε : K → ℝ)

/-- The boundary partition function of the decoupled impurity (no positivity of `β` needed). -/
theorem zB_decoupled_eq (β : ℝ) : (decoupledImpurity K ε).zB β = impurityZ ε β :=
  vacuum_amplitude ε β

set_option linter.unusedVariables false in
/-- The boundary partition function of the decoupled impurity is its own partition function,
`z_B(β) = ∑ₖ e^{-βεₖ}`. -/
theorem zB_decoupled {β : ℝ} (hβ : 0 < β) :
    (decoupledImpurity K ε).zB β = ∑ k, Real.exp (-(β * ε k)) :=
  zB_decoupled_eq ε β

/-- The strip partition function is the square of the single-end partition function, so the
open/closed duality (6) holds with `c = 0` and `‖e^{-πuD}|B_β⟩‖ = z_B(β)`. -/
theorem Zstrip_decoupled (L β : ℝ) :
    (decoupledImpurity K ε).Zstrip L β = (∑ k, Real.exp (-(β * ε k))) ^ 2 :=
  tsum_prod_exp ε β

/-- The boundary free energy of the decoupled impurity is its own free energy. -/
theorem FB_decoupled :
    (decoupledImpurity K ε).FB = fun T => -T * Real.log (laplaceSum 1 ε (1 / T)) := by
  funext T
  rw [BoundaryFlow.FB, zB_decoupled_eq, laplaceSum_one_fintype]

/-- The boundary entropy of the decoupled impurity is the Gibbs entropy of the impurity. -/
theorem sB_decoupled {T : ℝ} (hT : 0 < T) :
    (decoupledImpurity K ε).sB T = gibbsEntropy ε (1 / T) := by
  rw [BoundaryFlow.sB, FB_decoupled, deriv_freeEnergy (impurity_summable ε) hT, neg_neg]

/-- For the decoupled impurity the main bound (3) reads `0 ≤ S`. -/
theorem main_bound_decoupled {T : ℝ} (hT : 0 < T) :
    -trivialBulk.I3 - trivialBulk.c ≤ (decoupledImpurity K ε).sB T := by
  rw [sB_decoupled ε hT]
  change -(0 : ℝ) - 0 ≤ _
  simpa using gibbsEntropy_nonneg (impurity_summable ε) (one_div_pos.2 hT)

/-- Low-temperature limit: `s_B(T) → log (ground-state degeneracy)` as `T ↓ 0`. -/
theorem tendsto_sB_decoupled_zero :
    Tendsto (decoupledImpurity K ε).sB (𝓝[>] 0) (𝓝 (Real.log (groundDegeneracy ε))) := by
  have hinv : Tendsto (fun T : ℝ => 1 / T) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  refine ((tendsto_gibbsEntropy_atTop ε).comp hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  exact (sB_decoupled ε hT).symm

/-- The residual entropy of the decoupled impurity is the logarithm of its ground-state
degeneracy. -/
theorem s0_decoupled :
    (decoupledImpurity K ε).s0 = Real.log (groundDegeneracy ε) :=
  (tendsto_sB_decoupled_zero ε).limUnder_eq

/-- High-temperature limit: `s_B(T) → log (number of levels)` as `T → ∞`. -/
theorem tendsto_sB_decoupled_atTop :
    Tendsto (decoupledImpurity K ε).sB atTop (𝓝 (Real.log (Fintype.card K))) := by
  have hinv : Tendsto (fun T : ℝ => 1 / T) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h := ((continuous_gibbsEntropy ε).tendsto 0).comp hinv
  rw [gibbsEntropy_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (sB_decoupled ε hT).symm

end Thermodynamics

/-! ### Eq. (1) in the model: the strip entropy is twice the boundary entropy -/

section Strip

variable {K : Type} [Fintype K] [Nonempty K] (ε : K → ℝ)

/-- The entropy of two decoupled ends is additive. -/
theorem gibbsEntropy_prod (β : ℝ) :
    gibbsEntropy (fun n : K × K => ε n.1 + ε n.2) β = 2 * gibbsEntropy ε β := by
  have hZpos : 0 < ∑ k, Real.exp (-(β * ε k)) := impurityZ_pos ε β
  have hexp : ∀ j k : K, Real.exp (-(β * (ε j + ε k)))
      = Real.exp (-(β * ε j)) * Real.exp (-(β * ε k)) := by
    intro j k
    rw [← Real.exp_add]
    congr 1
    ring
  have hZ : ∑ n : K × K, Real.exp (-(β * (ε n.1 + ε n.2)))
      = (∑ k, Real.exp (-(β * ε k))) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hexp j k
  have hM : ∑ n : K × K, (ε n.1 + ε n.2) * Real.exp (-(β * (ε n.1 + ε n.2)))
      = 2 * (∑ k, Real.exp (-(β * ε k))) * ∑ k, ε k * Real.exp (-(β * ε k)) := by
    have e : 2 * (∑ k, Real.exp (-(β * ε k))) * ∑ k, ε k * Real.exp (-(β * ε k))
        = (∑ k, ε k * Real.exp (-(β * ε k))) * (∑ k, Real.exp (-(β * ε k)))
          + (∑ k, Real.exp (-(β * ε k))) * ∑ k, ε k * Real.exp (-(β * ε k)) := by ring
    rw [e, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hexp]
    ring
  rw [gibbsEntropy_fintype, gibbsEntropy_fintype, hZ, hM, Real.log_pow]
  field_simp
  push_cast
  ring

/-- The strip entropy of the decoupled model is exactly twice the impurity entropy, for every
width `L`. -/
theorem SBB_decoupled (L T : ℝ) :
    (decoupledImpurity K ε).SBB L T = 2 * gibbsEntropy ε (1 / T) :=
  gibbsEntropy_prod ε (1 / T)

/-- In the decoupled model the definition (1) of the boundary entropy holds exactly at every
strip width `L` (no limit is needed, since `c = 0` and the two ends do not interact). -/
theorem eq1_decoupled (L : ℝ) {T : ℝ} (hT : 0 < T) :
    (1 / 2 : ℝ) * ((decoupledImpurity K ε).SBB L T - π * trivialBulk.c / 3 * L * T)
      = (decoupledImpurity K ε).sB T := by
  rw [SBB_decoupled, sB_decoupled ε hT]
  change (1 / 2 : ℝ) * (2 * gibbsEntropy ε (1 / T) - π * 0 / 3 * L * T) = _
  ring

end Strip

/-! ### Unbounded entropy loss at fixed bulk data -/

/-- The spectrum of an impurity with a unique ground state at energy `0` and `n` excited levels
at energy `Δ`. -/
def excitedLevels (n : ℕ) (Δ : ℝ) : Option (Fin n) → ℝ
  | none => 0
  | some _ => Δ

/-- The ground state of `excitedLevels n Δ` has energy `0`. -/
@[simp] theorem excitedLevels_none (n : ℕ) (Δ : ℝ) : excitedLevels n Δ none = 0 := rfl

/-- The excited states of `excitedLevels n Δ` have energy `Δ`. -/
@[simp] theorem excitedLevels_some (n : ℕ) (Δ : ℝ) (i : Fin n) :
    excitedLevels n Δ (some i) = Δ := rfl

/-- The partition function `1 + n e^{-βΔ}`. -/
theorem impurityZ_excitedLevels (n : ℕ) (Δ β : ℝ) :
    impurityZ (excitedLevels n Δ) β = 1 + n * Real.exp (-(β * Δ)) := by
  simp [impurityZ, Fintype.sum_option]

/-- The ground-state energy of `excitedLevels n Δ` is `0` when `Δ > 0`. -/
theorem groundEnergy_excitedLevels (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    groundEnergy (excitedLevels n Δ) = 0 := by
  refine le_antisymm (groundEnergy_le (excitedLevels n Δ) none) ?_
  refine (Finset.le_inf'_iff _ _).2 fun k _ => ?_
  cases k with
  | none => exact le_rfl
  | some i => exact hΔ.le

/-- The ground state of `excitedLevels n Δ` is unique when `Δ > 0`. -/
theorem groundDegeneracy_excitedLevels (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    groundDegeneracy (excitedLevels n Δ) = 1 := by
  classical
  rw [groundDegeneracy, groundEnergy_excitedLevels n hΔ, Finset.card_eq_one]
  refine ⟨none, ?_⟩
  ext k
  cases k with
  | none => simp
  | some i => simp [hΔ.ne']

/-- With a unique ground state the residual entropy vanishes: `s_B(0) = 0`. -/
theorem s0_excitedLevels (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (decoupledImpurity _ (excitedLevels n Δ)).s0 = 0 := by
  rw [s0_decoupled, groundDegeneracy_excitedLevels n hΔ]
  simp

/-- At high temperature all `n + 1` levels are populated: `s_B(T) → log (n + 1)`. -/
theorem tendsto_sB_excitedLevels_atTop (n : ℕ) (Δ : ℝ) :
    Tendsto (decoupledImpurity _ (excitedLevels n Δ)).sB atTop (𝓝 (Real.log (n + 1))) := by
  have h := tendsto_sB_decoupled_atTop (excitedLevels n Δ)
  simpa using h

/-- The boundary entropy of the impurity `excitedLevels n Δ` in closed form:
`s_B(T) = log (1 + n e^{-Δ/T}) + (Δ/T) n e^{-Δ/T} / (1 + n e^{-Δ/T})`. -/
theorem sB_excitedLevels (n : ℕ) (Δ : ℝ) {T : ℝ} (hT : 0 < T) :
    (decoupledImpurity _ (excitedLevels n Δ)).sB T
      = Real.log (1 + n * Real.exp (-(Δ / T)))
        + Δ / T * (n * Real.exp (-(Δ / T))) / (1 + n * Real.exp (-(Δ / T))) := by
  have e : 1 / T * Δ = Δ / T := by ring
  have hM : ∑ k, excitedLevels n Δ k * Real.exp (-(1 / T * excitedLevels n Δ k))
      = n * (Δ * Real.exp (-(Δ / T))) := by
    rw [Fintype.sum_option]
    simp only [excitedLevels_none, excitedLevels_some, zero_mul, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e]
  rw [sB_decoupled _ hT, gibbsEntropy, laplaceSum_one_fintype, impurityZ_excitedLevels,
    laplaceMoment_one_fintype, hM, e]
  ring

/-- The entropy of the impurity is at least `log (1 + n e^{-Δ/T})`. -/
theorem log_le_sB_excitedLevels (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) {T : ℝ} (hT : 0 < T) :
    Real.log (1 + n * Real.exp (-(Δ / T)))
      ≤ (decoupledImpurity _ (excitedLevels n Δ)).sB T := by
  rw [sB_excitedLevels n Δ hT]
  have : 0 ≤ Δ / T * (n * Real.exp (-(Δ / T))) / (1 + n * Real.exp (-(Δ / T))) := by
    positivity
  linarith

/-- The bound `s_B(0) ≥ -I⁽³⁾(1/2) - c` (Eq. (3), `BoundaryFlow.s0_ge`) is saturated by a
decoupled impurity with a unique ground state over the trivial bulk theory, so it cannot be
improved for this bulk theory. -/
theorem s0_eq_bound_of_unique_ground_state (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (decoupledImpurity _ (excitedLevels n Δ)).s0 = -trivialBulk.I3 - trivialBulk.c := by
  rw [s0_excitedLevels n hΔ]
  simp

/-- The entropy lost upon cooling from any fixed temperature `T₀ > 0` is unbounded in the number
`n` of levels (at any fixed excitation energy `Δ > 0`), in the same (trivial) bulk theory. -/
theorem entropy_loss_unbounded_at {T₀ : ℝ} (hT₀ : 0 < T₀) {Δ : ℝ} (hΔ : 0 < Δ) (M : ℝ) :
    ∃ n : ℕ, M ≤ (decoupledImpurity _ (excitedLevels n Δ)).sB T₀
      - (decoupledImpurity _ (excitedLevels n Δ)).s0 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp (M + Δ / T₀))
  refine ⟨n, ?_⟩
  rw [s0_excitedLevels n hΔ, sub_zero]
  refine le_trans ?_ (log_le_sB_excitedLevels n hΔ hT₀)
  have h1 : Real.exp M ≤ (n : ℝ) * Real.exp (-(Δ / T₀)) := by
    have : Real.exp M = Real.exp (M + Δ / T₀) * Real.exp (-(Δ / T₀)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
  have h2 : Real.exp M ≤ 1 + (n : ℝ) * Real.exp (-(Δ / T₀)) := by linarith
  calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
    _ ≤ Real.log (1 + (n : ℝ) * Real.exp (-(Δ / T₀))) := Real.log_le_log (Real.exp_pos M) h2

/-- "The loss can be arbitrarily large in the same bulk theory, since even a decoupled impurity
with a unique ground state can have arbitrarily many levels below `T₀`." -/
theorem entropy_loss_unbounded : ∀ M : ℝ, ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K)
    (ε : K → ℝ) (T₀ : ℝ), 0 < T₀ ∧
      M ≤ (decoupledImpurity K ε).sB T₀ - (decoupledImpurity K ε).s0 := by
  intro M
  obtain ⟨n, hn⟩ := entropy_loss_unbounded_at one_pos one_pos M
  exact ⟨Option (Fin n), inferInstance, inferInstance, excitedLevels n 1, 1, one_pos, hn⟩

end ImpurityBound.Model

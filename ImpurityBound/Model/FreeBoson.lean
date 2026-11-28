import Mathlib
import ImpurityBound.Model.FreeBoson.Modular
import ImpurityBound.Model.FreeBoson.Hilbert
import ImpurityBound.Core.LowTemperature
import ImpurityBound.Analysis.DirichletTestFunctions

/-!
# A model of all hypotheses with `c = 1` (module X3)

The theorems of this development are statements about arbitrary inhabitants of the three
hypothesis structures `BulkCFT`, `BoundaryFlow`, `TwistData` of `ImpurityBound.Core.Setup`, which
encode the physical inputs of the paper

> *Bulk Entanglement Bounds Quantum Impurity Entropy from Below*.

`ImpurityBound.Model.Trivial` shows that these hypotheses are jointly satisfiable, but only with
`c = 0` and a one-dimensional bulk state space, where the closed-channel state is necessarily a
multiple of the vacuum.  This file constructs inhabitants

* `freeBosonBulk : BulkCFT` with central charge `c = 1`, an infinite-dimensional state space,
  a unique vacuum and gap `Δ₁ = 1`,
* `freeBosonFlow : BoundaryFlow freeBosonBulk`, whose closed-channel state has excited
  components (`meanD_freeBoson_pos`: `⟨D⟩_{ψ_u} > 0`; `a0_freeBoson_lt_one`: `a₀(u) < 1`),
* `freeBosonTwist : TwistData freeBosonBulk` (and a second one, `freeBosonTwistVac`, normalised
  to the vacuum contribution at `x → 0`),

so that the hypotheses of the paper are jointly satisfiable with `c = 1` and a non-degenerate
closed-channel state (`exists_model_c_one`, `exists_model_c_one_nondegenerate`).  Every field of
the three structures is proved; nothing is assumed.

## Caveat: this is a mathematical inhabitant

The *partition function* of the model is that of the free boson: the strip spectrum is
`openEnergy s / L` with `openEnergy (m, o) = π (m²/2 + level o - 1/24)`, the closed-channel
scaling dimensions are `closedDim (m, o) = m² + 2 level o`, and the open/closed duality (6) is
the modular `S`-invariance of the `c = 1` character `θ₃/η`
(`ImpurityBound.Model.FreeBoson.open_closed_duality`, module X1).  But the three-holed-sphere
amplitude `P`, the disk-automorphism unitary `U` and the reflection `Θ` are **constructed for the
purpose** of satisfying the hypotheses (module X2); they are *not* claimed to be the sewing
amplitude, the Möbius unitary and the reflection of the actual free-boson CFT, the number
`I⁽³⁾(1/2) := log (3 + M)` is *not* claimed to be the Rényi mutual information of the free boson,
and the functions `I3fun` of `freeBosonTwist` and `freeBosonTwistVac` are not claimed to be its
mutual information either (the first one, `I⁽³⁾(1/2) + (2/9) log (2x)`, is even negative for small
`x`).  The state space is doubled for the sake of Eq. (S2): besides the
states `(s, false)`, `s : St`, of dimension `closedDim s`, there are partner states `(s, true)` of
dimension `(2λ - 1) closedDim s` (and `1` for the partner of the vacuum), which do not occur in
the boundary state.  What the model proves is the *joint satisfiability* of the hypotheses of the
paper in a situation which is not degenerate; it is not a derivation of these hypotheses for the
free boson.

## The data (sentences/equations of the paper whose hypotheses are modelled)

* *"The bulk is a compact, unitary conformal field theory (CFT) with a unique vacuum and
  `c_L = c_R = c`"*: `c = 1`; index set `ι = St × Bool`, state space `H = ℓ²(St × Bool)` with its
  standard Hilbert basis; scaling dimensions `Δ = bulkDim = dimPair (0, vac) closedDim λ`
  (`λ = Geometry.lamStar`); vacuum `((0, vac), false)`; gap `Δ₁ = 1` (`one_le_bulkDim`).
* Eq. (14), *"`log ‖P‖_HS ≤ I⁽³⁾(1/2)`. This bounds the amplitude for any three unit bulk
  states"*, and *"Filling one hole with the vacuum leaves an annulus"* with transfer operator
  `e^{-πD/3} U e^{-ℓD}` (Sec. S4): `P = fakeP Ω Θ A M` with `Θ = conjOp` (complex conjugation),
  `U = rot` (rotation by 45° between each non-vacuum state and its partner),
  `A = transfer = e^{-πD/3} U e^{-ℓD}` (`ℓ = Geometry.ellStar`),
  `M = sewM = ‖ψ_{1/3}‖² = ∑ₛ e^{-(2π/3) closedDim s}` and `I⁽³⁾(1/2) = log (3 + M)`.
* Eq. (6), *"`Z(L, β) = Tr e^{-βH_BB(L)} = e^{πcL/(6β)} ‖e^{-πLD/β}|B_β⟩‖²`"*, and *"We assume a
  finite Gibbs trace for every `L, β > 0`"*: strip spectrum `κ L = St`, `E L s = openEnergy s / L`;
  closed-channel states `ψt β u = bdyVec u = ∑ₛ e^{-πu closedDim s} |s, false⟩`, independent of
  `β` (a conformal boundary); `stripZ_duality` is Eq. (6) with `c = 1`.
* *"Its amplitude `z_B(β) = ⟨0|B_β⟩` is the boundary partition function"* and the thermal
  g-theorem (*"The thermal g-theorem makes `F_B` concave"*): `z_B = 1` (`zB_freeBoson`), so
  `F_B = 0`.
* Eq. (11) and *"`p ≥ -πc/(24L²)`. The right-hand side is the ground-state Casimir pressure for
  identical conformal boundary conditions at the two ends"*: the pressure of the model is
  `p = ⟨openEnergy⟩/L² ≥ -π/(24L²)` (`hasDerivAt_log_stripZ`, `pressure_strip_ge`), because the
  open-channel ground state has the Casimir energy `-π/(24L)`; the chiral components are
  `τ₊ = τ₋ = p/2`, and they satisfy the quantum energy inequality (11) with `c = 1` by
  `qei_of_lower_bound` (`qei_strip`).
* *"Writing `Θ` for the antilinear reflection, `⟨ψ_u|P(Θv, w)⟩` is therefore a positive
  semidefinite form"*: `rp_bdyVec`, from `fakeP_rp_realVec` and
  `‖A†ψ_u‖ ≤ ‖ψ_{u+1/3}‖ ≤ ‖ψ_{1/3}‖ = √M`.
* Eq. (S2), *"`⟨D⟩_{U†ψ_u} = λ⟨D⟩_{ψ_u}`"*: `mobius_bdyVec`, from the energy law of `rot`.
* Eq. (13) and the crossing equation *"`I⁽³⁾(x) - I⁽³⁾(1-x) = (2c/9) log (x/(1-x))`"*, together
  with *"In radial quantization, `e^{2I⁽³⁾(x)}` is a sum of powers of `x` with nonnegative
  coefficients"*: `freeBosonTwist`, `I3fun x = I⁽³⁾(1/2) + (2/9) log (2x)`, i.e.
  `e^{2 I3fun x} = e^{2I⁽³⁾(1/2)} 2^{4/9} x^{4/9}`, a single positive power.  For this twist data
  the second line of Eq. (3) (`TwistData.tangent_bound`) is an equality
  (`freeBosonTwist_I3fun`).  A second inhabitant, `freeBosonTwistVac`, has
  `e^{2 I3fun x} = (1 - x)^{-4/9} + B x^{4/9}` with `B = 2^{4/9} ((3 + M)² - 2^{4/9}) ≥ 0`: the
  binomial series of `(1 - x)^{-4/9}` has nonnegative coefficients and starts with the vacuum
  contribution `1`, so this `I3fun` is nonnegative on `(0, 1)` and tends to `0` as `x → 0`
  (`freeBosonTwistVac_nonneg`, `tendsto_freeBosonTwistVac`), as a mutual information should.

## The statements of the paper in the model

* `zB_freeBoson`, `sB_freeBoson`, `s0_freeBoson`: `z_B(β) = 1`, `s_B(T) = 0`, `s_B(0) = 0`
  (a conformal boundary with `g = 1`); the main bound (3) reads `-log (3 + M) - 1 ≤ 0`
  (`main_bound_freeBoson`, with strict inequality).
* `meanD_freeBoson`: `⟨D⟩_{ψ_u} = ∑ₛ Δ(s) e^{-2πuΔ(s)} / ∑ₛ e^{-2πuΔ(s)}`, which is positive
  (`meanD_freeBoson_pos`); `a0_freeBoson`, `a0_freeBoson_lt_one`: the vacuum amplitude of Eq. (7)
  is `a₀(u) = (∑ₛ e^{-2πuΔ(s)})^{-1/2} < 1`.
* `meanD_freeBoson_le`: Eq. (12) in the model,
  `∑ₛ Δ(s) e^{-2πuΔ(s)} / ∑ₛ e^{-2πuΔ(s)} ≤ (1/12) (1 + 1/(4u²))`, an inequality between
  theta-type series obtained here from the general theorem `BoundaryFlow.meanD_le`.

## Interface

`freeBosonBulk`, `freeBosonFlow`, `freeBosonTwist`, `freeBosonBulk_c`, `exists_model_c_one`,
`meanD_freeBoson_pos`.

## Deviations from the blueprint

* `meanD_freeBoson_pos` has the hypothesis `0 < u` (the blueprint lists none).  It is necessary:
  for `u ≤ 0` the series `∑ₛ e^{-2πu closedDim s}` diverges, `ψt β u` is the junk value `0`, and
  `meanD β u = 0 / 0 = 0` in Lean (`meanD_freeBoson_of_nonpos`).  The fields of `BoundaryFlow`
  only concern `u > 0`.
* The interface lives in `namespace ImpurityBound.Model` (like `trivialBulk` of module W5); the
  auxiliary definitions and lemmas live in `ImpurityBound.Model.FreeBoson` (like modules X1, X2).
* Additions to the blueprint: the second twist data `freeBosonTwistVac`, the sharper existence
  statement `exists_model_c_one_nondegenerate`, and the evaluation of the quantities of the paper
  in the model (`zB_freeBoson`, `sB_freeBoson`, `s0_freeBoson`, `main_bound_freeBoson`,
  `meanD_freeBoson`, `meanD_freeBoson_le`, `a0_freeBoson`, `a0_freeBoson_lt_one`).

All fields of the three structures turned out to be satisfiable by the construction described in
the blueprint; no field had to be weakened and no hypothesis was added.
-/

open scoped InnerProductSpace ContDiff ComplexConjugate
open Real Filter Topology MeasureTheory

namespace ImpurityBound.Model

namespace FreeBoson

/-! ### The closed channel: dimensions and the states `e^{-πuD}|B⟩` -/

/-- The closed-channel vacuum label `(m, o) = (0, vac)`. -/
abbrev stVac : St := (0, Osc.vac)

/-- The scaling dimensions of the model on the doubled index set `St × Bool`:
`bulkDim (s, false) = closedDim s`, and the partner state `(s, true)` has dimension
`(2λ - 1) closedDim s` for `s ≠ (0, vac)` and `1` for `s = (0, vac)`, with
`λ = Geometry.lamStar`. -/
noncomputable def bulkDim : St × Bool → ℝ := dimPair stVac closedDim Geometry.lamStar

/-- Unitarity: scaling dimensions are nonnegative. -/
theorem bulkDim_nonneg (i : St × Bool) : 0 ≤ bulkDim i :=
  dimPair_nonneg stVac closedDim_nonneg Geometry.one_le_lamStar i

/-- The vacuum has dimension zero. -/
theorem bulkDim_vac : bulkDim (stVac, false) = 0 :=
  dimPair_vac closedDim_vac Geometry.lamStar

/-- The states `(s, false)` carry the free-boson dimensions `closedDim s`. -/
@[simp] theorem bulkDim_false (s : St) : bulkDim (s, false) = closedDim s :=
  dimPair_false stVac closedDim Geometry.lamStar s

/-- Unique vacuum and gap `Δ₁ = 1`: every state other than the vacuum has dimension `≥ 1`. -/
theorem one_le_bulkDim (i : St × Bool) (hi : i ≠ (stVac, false)) : 1 ≤ bulkDim i :=
  le_dimPair Geometry.one_le_lamStar zero_le_one le_rfl one_le_closedDim i hi

/-- The coefficients `e^{-πu Δ(s)}` of the closed-channel state `e^{-πuD}|B⟩`, `|B⟩ = ∑ₛ |s⟩`. -/
noncomputable def bdyCoeff (u : ℝ) (s : St) : ℝ := Real.exp (-(π * u * closedDim s))

/-- The coefficients are positive. -/
theorem bdyCoeff_pos (u : ℝ) (s : St) : 0 < bdyCoeff u s := Real.exp_pos _

/-- The vacuum coefficient is `1` (boundary degeneracy `g = 1`). -/
@[simp] theorem bdyCoeff_vac (u : ℝ) : bdyCoeff u stVac = 1 := by
  simp [bdyCoeff]

/-- `(e^{-πuΔ})² = e^{-2πuΔ}`. -/
theorem bdyCoeff_sq (u : ℝ) (s : St) :
    bdyCoeff u s ^ 2 = Real.exp (-(2 * π * u * closedDim s)) := by
  rw [bdyCoeff, sq, ← Real.exp_add]
  congr 1
  ring

/-- The closed-channel state is normalisable for `u > 0`. -/
theorem summable_bdyCoeff_sq {u : ℝ} (hu : 0 < u) : Summable (fun s => bdyCoeff u s ^ 2) := by
  simp only [bdyCoeff_sq]
  exact summable_closed (t := 2 * π * u) (by positivity)

/-- The closed-channel state has finite energy for `u > 0`. -/
theorem summable_closedDim_mul_bdyCoeff_sq {u : ℝ} (hu : 0 < u) :
    Summable (fun s => closedDim s * bdyCoeff u s ^ 2) :=
  summable_mul_exp_sq closedDim_nonneg (a := π * u) (by positivity)
    (summable_closed (t := π * u) (by positivity))

/-- Semigroup law of the coefficients: `e^{-πtΔ} e^{-πuΔ} = e^{-π(u+t)Δ}`. -/
theorem exp_mul_bdyCoeff (t u : ℝ) (s : St) :
    Real.exp (-(π * t * closedDim s)) * bdyCoeff u s = bdyCoeff (u + t) s := by
  rw [bdyCoeff, bdyCoeff, ← Real.exp_add]
  congr 1
  ring

/-- For `u ≤ 0` the coefficients `e^{-πuΔ(s)} ≥ 1` are not square summable. -/
theorem not_summable_bdyCoeff_sq {u : ℝ} (hu : u ≤ 0) :
    ¬ Summable (fun s => bdyCoeff u s ^ 2) := by
  intro h
  have h1 : ∀ s : St, (1 : ℝ) ≤ bdyCoeff u s ^ 2 := fun s => by
    rw [bdyCoeff_sq]
    refine Real.one_le_exp ?_
    have h2 : 0 ≤ 2 * π * (-u) * closedDim s :=
      mul_nonneg (mul_nonneg (by positivity) (neg_nonneg.2 hu)) (closedDim_nonneg s)
    linarith
  have h3 := h.tendsto_cofinite_zero.eventually (gt_mem_nhds (zero_lt_one' ℝ))
  rw [Filter.eventually_cofinite] at h3
  exact h3.not_infinite (by
    convert Set.infinite_univ (α := St) using 1
    exact Set.eq_univ_of_forall fun s => not_lt.2 (h1 s))

/-- The closed-channel state `e^{-πuD}|B⟩ = ∑ₛ e^{-πu Δ(s)} |s, false⟩` of the model
(for `u ≤ 0` it is not normalisable and the junk value is `0`). -/
noncomputable def bdyVec (u : ℝ) : PairSpace St := realVec (bdyCoeff u)

/-- For `u ≤ 0` the vector `bdyVec u` is the junk value `0`. -/
theorem bdyVec_of_nonpos {u : ℝ} (hu : u ≤ 0) : bdyVec u = 0 :=
  realVec_of_not_summable (not_summable_bdyCoeff_sq hu)

/-- The closed-channel norm: `‖e^{-πuD}|B⟩‖² = ∑ₛ e^{-2πu Δ(s)}`. -/
theorem norm_sq_bdyVec {u : ℝ} (hu : 0 < u) :
    ‖bdyVec u‖ ^ 2 = ∑' s : St, Real.exp (-(2 * π * u * closedDim s)) := by
  rw [bdyVec, norm_sq_realVec (summable_bdyCoeff_sq hu)]
  exact tsum_congr fun s => bdyCoeff_sq u s

/-- Closed-channel evolution: `e^{-πtD} e^{-πuD}|B⟩ = e^{-π(u+t)D}|B⟩`. -/
theorem expNegD_bdyVec {u : ℝ} (hu : 0 < u) {t : ℝ} (ht : 0 ≤ t) :
    expNegD (stdBasis (St × Bool)) bulkDim (π * t) (bdyVec u) = bdyVec (u + t) := by
  rw [bdyVec, bulkDim, expNegD_realVec stVac closedDim_nonneg Geometry.one_le_lamStar
    (by positivity) (summable_bdyCoeff_sq hu), bdyVec]
  congr 1
  funext s
  exact exp_mul_bdyCoeff t u s

/-- The norm of `e^{-πuD}|B⟩` decreases with `u`. -/
theorem norm_bdyVec_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : ‖bdyVec v‖ ≤ ‖bdyVec u‖ := by
  refine norm_realVec_le (summable_bdyCoeff_sq hu) fun s => ?_
  rw [abs_of_pos (bdyCoeff_pos v s), abs_of_pos (bdyCoeff_pos u s), bdyCoeff, bdyCoeff,
    Real.exp_le_exp]
  have h := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 huv)) (closedDim_nonneg s)
  nlinarith

/-- The vacuum amplitude of the closed-channel state: `⟨0|e^{-πuD}|B⟩ = 1`. -/
theorem inner_vac_bdyVec {u : ℝ} (hu : 0 < u) :
    ⟪stdBasis (St × Bool) (stVac, false), bdyVec u⟫_ℂ = 1 := by
  rw [bdyVec, inner_stdBasis_realVec_false (summable_bdyCoeff_sq hu), bdyCoeff_vac]
  simp

/-- The closed-channel state is not a multiple of the vacuum: `‖e^{-πuD}|B⟩‖² > 1 = |⟨0|B⟩|²`
(the state `(m, o) = (1, vac)` of dimension `1` contributes `e^{-2πu}`). -/
theorem one_lt_norm_sq_bdyVec {u : ℝ} (hu : 0 < u) : 1 < ‖bdyVec u‖ ^ 2 := by
  rw [norm_sq_bdyVec hu]
  have hs : Summable (fun s : St => Real.exp (-(2 * π * u * closedDim s))) :=
    summable_closed (t := 2 * π * u) (by positivity)
  have hne : stVac ≠ ((1, Osc.vac) : St) := by simp [stVac]
  have h := hs.sum_le_tsum {stVac, ((1, Osc.vac) : St)} fun s _ => (Real.exp_pos _).le
  rw [Finset.sum_pair hne, closedDim_vac, closedDim_one_vac, mul_zero, neg_zero,
    Real.exp_zero] at h
  have hpos := Real.exp_pos (-(2 * π * u * 1))
  linarith

/-! ### The sewing data: the constant `M` and the transfer operator -/

/-- The constant `M = ‖e^{-πD/3}|B⟩‖² = ∑ₛ e^{-(2π/3) Δ(s)}` of the model amplitude
`fakeP Ω Θ A M`; the model has `I⁽³⁾(1/2) = log (3 + M)`. -/
noncomputable def sewM : ℝ := ‖bdyVec (1 / 3)‖ ^ 2

/-- `M ≥ 0`. -/
theorem sewM_nonneg : 0 ≤ sewM := sq_nonneg _

/-- `M > 1`. -/
theorem one_lt_sewM : 1 < sewM := one_lt_norm_sq_bdyVec (by norm_num)

/-- `M = ∑ₛ e^{-(2π/3) Δ(s)}`. -/
theorem sewM_eq : sewM = ∑' s : St, Real.exp (-(2 * π * (1 / 3) * closedDim s)) :=
  norm_sq_bdyVec (by norm_num)

/-- The transfer operator `A = e^{-πD/3} U e^{-ℓD}` of the vacuum-filled annulus (Sec. S4), with
`U = rot` and `ℓ = Geometry.ellStar`. -/
noncomputable def transfer : PairSpace St →L[ℂ] PairSpace St :=
  transferOp (stdBasis (St × Bool)) bulkDim (rot stVac) (π / 3) Geometry.ellStar

/-- The transfer operator fixes the vacuum. -/
theorem transfer_vac : transfer (stdBasis (St × Bool) (stVac, false))
    = stdBasis (St × Bool) (stVac, false) :=
  transferOp_vac (stdBasis (St × Bool)) bulkDim_nonneg (by positivity) Geometry.ellStar_pos.le
    bulkDim_vac (rot_vac stVac)

/-- The transfer operator is a contraction. -/
theorem norm_transfer_le (x : PairSpace St) : ‖transfer x‖ ≤ ‖x‖ :=
  norm_transferOp_apply_le (stdBasis (St × Bool)) bulkDim_nonneg (rot stVac) (by positivity)
    Geometry.ellStar_pos.le x

/-! ### The open channel: Gibbs trace, duality, pressure and the energy inequality -/

/-- Finite Gibbs trace of the open-channel spectrum, in the form used by `DiscreteLaplace`. -/
theorem summable_open_one :
    ∀ t : ℝ, 0 < t → Summable (fun s : St => (1 : St → ℝ) s * Real.exp (-(t * openEnergy s))) :=
  DiscreteLaplace.one_weight_summable fun _ ht => summable_open ht

/-- The Boltzmann weight of the strip level `openEnergy s / L`. -/
theorem strip_weight (β L : ℝ) (s : St) :
    Real.exp (-(β * (openEnergy s / L))) = Real.exp (-(β / L * openEnergy s)) := by
  congr 2
  ring

/-- *"We assume a finite Gibbs trace for every `L, β > 0`"*: it holds for the strip spectrum
`openEnergy s / L`. -/
theorem summable_strip {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    Summable (fun s : St => Real.exp (-(β * (openEnergy s / L)))) :=
  (summable_open (div_pos hβ hL)).congr fun s => (strip_weight β L s).symm

/-- The strip partition function depends on `β/L` only. -/
theorem stripZ_eq_laplaceSum (β L : ℝ) :
    ∑' s : St, Real.exp (-(β * (openEnergy s / L))) = laplaceSum 1 openEnergy (β / L) := by
  rw [laplaceSum_one]
  exact tsum_congr (strip_weight β L)

/-- Eq. (6) in the model, with `c = 1`:
`Tr e^{-βH_BB(L)} = e^{πL/(6β)} ‖e^{-πLD/β}|B⟩‖²`. -/
theorem stripZ_duality {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    ∑' s : St, Real.exp (-(β * (openEnergy s / L)))
      = Real.exp (π * 1 * L / (6 * β)) * ‖bdyVec (L / β)‖ ^ 2 := by
  have hx : 0 < L / β := div_pos hL hβ
  rw [norm_sq_bdyVec hx]
  have h := open_closed_duality hx
  have e1 : π * 1 * L / (6 * β) = π * (L / β) / 6 := by
    field_simp
  rw [e1, ← h]
  refine tsum_congr fun s => ?_
  congr 2
  field_simp

/-- The open-channel spectrum is bounded below by the Casimir energy: the first moment sum is at
least `-(π/24)` times the partition sum. -/
theorem neg_pi_div_mul_le_moment {t : ℝ} (ht : 0 < t) :
    -(π / 24) * laplaceSum 1 openEnergy t ≤ laplaceMoment 1 openEnergy 1 t := by
  have h1 := hasSum_laplaceSum (w := 1) (E := openEnergy) summable_open_one ht
  have h2 := hasSum_laplaceMoment (w := 1) (E := openEnergy) DiscreteLaplace.one_weight_nonneg
    summable_open_one 1 ht
  have h3 := h2.add (h1.mul_left (π / 24))
  have h4 : 0 ≤ laplaceMoment 1 openEnergy 1 t + π / 24 * laplaceSum 1 openEnergy t := by
    refine h3.nonneg fun s => ?_
    have h5 := neg_pi_div_le_openEnergy s
    have he := Real.exp_pos (-(t * openEnergy s))
    simp only [Pi.one_apply, one_mul, pow_one]
    nlinarith
  linarith

/-- The `L`-derivative of `log Z(L, β)` in the model: `∂_L log Z = (β/L²) ⟨openEnergy⟩`, where
`⟨openEnergy⟩` is the Gibbs mean at inverse temperature `β/L`. -/
theorem hasDerivAt_log_stripZ {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    HasDerivAt (fun L' : ℝ => Real.log (∑' s : St, Real.exp (-(β * (openEnergy s / L')))))
      (laplaceMoment 1 openEnergy 1 (β / L) / laplaceSum 1 openEnergy (β / L) * (β / L ^ 2))
      L := by
  have ht : 0 < β / L := div_pos hβ hL
  have h1 := hasDerivAt_log_laplaceSum (w := 1) (E := openEnergy)
    DiscreteLaplace.one_weight_nonneg summable_open_one ⟨stVac, one_pos⟩ ht
  have h2 : HasDerivAt (fun L' : ℝ => β / L') (-(β / L ^ 2)) L := by
    have h := (hasDerivAt_inv hL.ne').const_mul β
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · ring
    · simp [div_eq_mul_inv]
  have h3 := HasDerivAt.comp L h1 h2
  simp only [stripZ_eq_laplaceSum]
  refine h3.congr_deriv ?_
  ring

/-- *"`p ≥ -πc/(24L²)`. The right-hand side is the ground-state Casimir pressure for identical
conformal boundary conditions at the two ends"*: in the model (`c = 1`) the pressure
`p = β⁻¹ ∂_L log Z = ⟨openEnergy⟩/L²` is at least `-π/(24L²)`, because every open-channel level is
at least the Casimir energy `-π/(24L)`. -/
theorem pressure_strip_ge {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    -(π / (24 * L ^ 2)) ≤ (1 / β) *
      deriv (fun L' : ℝ => Real.log (∑' s : St, Real.exp (-(β * (openEnergy s / L'))))) L := by
  have ht : 0 < β / L := div_pos hβ hL
  rw [(hasDerivAt_log_stripZ hL hβ).deriv]
  have hZ : 0 < laplaceSum 1 openEnergy (β / L) :=
    laplaceSum_pos DiscreteLaplace.one_weight_nonneg summable_open_one ⟨stVac, one_pos⟩ ht
  have hm : -(π / 24)
      ≤ laplaceMoment 1 openEnergy 1 (β / L) / laplaceSum 1 openEnergy (β / L) := by
    rw [le_div_iff₀ hZ]
    exact neg_pi_div_mul_le_moment ht
  have e : 1 / β * (laplaceMoment 1 openEnergy 1 (β / L) / laplaceSum 1 openEnergy (β / L)
      * (β / L ^ 2))
      = laplaceMoment 1 openEnergy 1 (β / L) / laplaceSum 1 openEnergy (β / L) / L ^ 2 := by
    field_simp
  rw [e, show -(π / (24 * L ^ 2)) = -(π / 24) / L ^ 2 by field_simp]
  exact div_le_div_of_nonneg_right hm (by positivity)

/-- Eq. (11) in the model: the pressure is the sum of two chiral components `τ₊ = τ₋ = p/2`,
each of which obeys the chiral quantum energy inequality with `c = 1` for smooth test functions
supported in a segment of length `< 2L` (by `qei_of_lower_bound`, since `p/2 ≥ -π/(48L²)`). -/
theorem qei_strip {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) : ∃ τp τm : ℝ,
    τp + τm = (1 / β) *
      deriv (fun L' : ℝ => Real.log (∑' s : St, Real.exp (-(β * (openEnergy s / L'))))) L ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ a b : ℝ, b - a < 2 * L ∧ tsupport φ ⊆ Set.Icc a b) →
      -((1 : ℝ) / (12 * π)) * ∫ x, deriv φ x ^ 2 ≤ τp * ∫ x, φ x ^ 2) ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ a b : ℝ, b - a < 2 * L ∧ tsupport φ ⊆ Set.Icc a b) →
      -((1 : ℝ) / (12 * π)) * ∫ x, deriv φ x ^ 2 ≤ τm * ∫ x, φ x ^ 2) := by
  have hp := pressure_strip_ge hL hβ
  set p := (1 / β) *
      deriv (fun L' : ℝ => Real.log (∑' s : St, Real.exp (-(β * (openEnergy s / L'))))) L
  have hτ : -(π * 1 / (48 * L ^ 2)) ≤ p / 2 := by
    have e : -(π * 1 / (48 * L ^ 2)) = -(π / (24 * L ^ 2)) / 2 := by
      field_simp
      ring
    rw [e]
    linarith
  exact ⟨p / 2, p / 2, add_halves p,
    fun φ hφ hs => qei_of_lower_bound zero_le_one hL hτ φ hφ hs,
    fun φ hφ hs => qei_of_lower_bound zero_le_one hL hτ φ hφ hs⟩

/-! ### Reflection positivity and Möbius covariance -/

/-- Reflection positivity in the model: `⟨ψ_u|P(Θv, v)⟩` is a nonnegative real for every `v`,
where `P = fakeP Ω Θ A M`.  The hypothesis `‖A†ψ_u‖² ≤ M ⟨ψ_u|Ω⟩²` of `fakeP_rp_realVec` holds
because `‖e^{-πD/3}ψ_u‖ = ‖ψ_{u+1/3}‖ ≤ ‖ψ_{1/3}‖ = √M` and `⟨ψ_u|Ω⟩ = 1`. -/
theorem rp_bdyVec {u : ℝ} (hu : 0 < u) (v : PairSpace St) :
    0 ≤ (⟪bdyVec u, fakeP (stdBasis (St × Bool) (stVac, false)) (conjOp (St × Bool)) transfer
        sewM (conjOp (St × Bool) v) v⟫_ℂ).re ∧
      (⟪bdyVec u, fakeP (stdBasis (St × Bool) (stVac, false)) (conjOp (St × Bool)) transfer
        sewM (conjOp (St × Bool) v) v⟫_ℂ).im = 0 := by
  refine fakeP_rp_realVec stVac closedDim_nonneg closedDim_vac Geometry.one_le_lamStar
    (a := π / 3) (by positivity) Geometry.ellStar_pos.le (summable_bdyCoeff_sq hu)
    (by rw [bdyCoeff_vac]; exact one_pos) ?_ v
  rw [bdyCoeff_vac, one_pow, mul_one]
  have e : (fun s => Real.exp (-(π / 3 * closedDim s)) * bdyCoeff u s)
      = bdyCoeff (u + 1 / 3) := by
    funext s
    rw [← exp_mul_bdyCoeff (1 / 3) u s]
    congr 3
    ring
  rw [e]
  have h := norm_bdyVec_le (u := 1 / 3) (v := u + 1 / 3) (by norm_num) (by linarith)
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Eq. (S2) in the model: `⟨D⟩_{U†ψ_u} = λ ⟨D⟩_{ψ_u}` (unnormalised), with `U = rot` and
`λ = Geometry.lamStar`. -/
theorem mobius_bdyVec {u : ℝ} (hu : 0 < u) :
    HasSum (fun i => bulkDim i * ‖⟪stdBasis (St × Bool) i, (rot stVac).symm (bdyVec u)⟫_ℂ‖ ^ 2)
      (Geometry.lamStar * ∑' i, bulkDim i * ‖⟪stdBasis (St × Bool) i, bdyVec u⟫_ℂ‖ ^ 2) :=
  rot_symm_energy_realVec closedDim_vac Geometry.lamStar (summable_bdyCoeff_sq hu)
    (summable_closedDim_mul_bdyCoeff_sq hu)

/-- The (unnormalised) energy of the closed-channel state:
`⟨ψ_u|D|ψ_u⟩ = ∑ₛ Δ(s) e^{-2πuΔ(s)}`. -/
theorem tsum_energy_bdyVec {u : ℝ} (hu : 0 < u) :
    ∑' i, bulkDim i * ‖⟪stdBasis (St × Bool) i, bdyVec u⟫_ℂ‖ ^ 2
      = ∑' s : St, closedDim s * Real.exp (-(2 * π * u * closedDim s)) := by
  rw [bdyVec, bulkDim, tsum_energy_realVec _ _ _ (summable_bdyCoeff_sq hu)]
  exact tsum_congr fun s => by rw [bdyCoeff_sq]

/-- The energy of the closed-channel state is positive: the state `(m, o) = (1, vac)` of
dimension `1` contributes `e^{-2πu}`. -/
theorem tsum_closedDim_mul_exp_pos {u : ℝ} (hu : 0 < u) :
    0 < ∑' s : St, closedDim s * Real.exp (-(2 * π * u * closedDim s)) := by
  have hs : Summable (fun s : St => closedDim s * Real.exp (-(2 * π * u * closedDim s))) :=
    (summable_closedDim_mul_bdyCoeff_sq hu).congr fun s => by rw [bdyCoeff_sq]
  refine hs.tsum_pos (fun s => mul_nonneg (closedDim_nonneg s) (Real.exp_pos _).le)
    (1, Osc.vac) ?_
  rw [closedDim_one_vac, one_mul]
  exact Real.exp_pos _

end FreeBoson

open FreeBoson

/-! ### The bulk theory -/

/-- **The model bulk theory with `c = 1`.**  State space `ℓ²(St × Bool)` with its standard
basis, scaling dimensions `bulkDim` (the free-boson dimensions `m² + 2 level` on the states
`(s, false)`, and `(2λ - 1)` times these on the partner states `(s, true)`), unique vacuum
`((0, vac), false)`, gap `1`; `Θ` = complex conjugation, `U = rot`,
`P = fakeP Ω Θ (e^{-πD/3} U e^{-ℓD}) M` with `M = sewM`, and `I⁽³⁾(1/2) = log (3 + M)`.

This is a mathematical inhabitant of `BulkCFT` (see the module docstring): `P`, `U`, `Θ` are
constructed for the purpose and are not claimed to be the sewing amplitude, Möbius unitary and
reflection of the free-boson CFT. -/
noncomputable def freeBosonBulk : BulkCFT where
  c := 1
  c_nonneg := zero_le_one
  ι := St × Bool
  H := PairSpace St
  basis := stdBasis (St × Bool)
  Δ := bulkDim
  vac := (stVac, false)
  Δ_vac := bulkDim_vac
  gap := 1
  gap_pos := one_pos
  gap_le := one_le_bulkDim
  I3 := Real.log (3 + sewM)
  Θ := conjOp (St × Bool)
  Θ_vac := conjOp_stdBasis _
  P := fakeP (stdBasis (St × Bool) (stVac, false)) (conjOp (St × Bool)) transfer sewM
  P_bound := by
    intro ψ v w
    rw [Real.exp_log (by have := sewM_nonneg; positivity)]
    exact fakeP_bound (norm_stdBasis _) _ norm_transfer_le sewM_nonneg ψ v w
  U := rot stVac
  U_vac := rot_vac stVac
  P_vac := by
    intro v
    exact fakeP_vac (norm_stdBasis _) _ transfer_vac sewM v

/-- The model bulk theory has central charge `c = 1`. -/
@[simp] theorem freeBosonBulk_c : freeBosonBulk.c = 1 := rfl

/-- The model bulk theory has gap `Δ₁ = 1`. -/
@[simp] theorem freeBosonBulk_gap : freeBosonBulk.gap = 1 := rfl

/-- In the model, `I⁽³⁾(1/2) = log (3 + M)` with `M = ∑ₛ e^{-(2π/3) Δ(s)}`. -/
theorem freeBosonBulk_I3 : freeBosonBulk.I3 = Real.log (3 + sewM) := rfl

/-- `I⁽³⁾(1/2) > 0` in the model. -/
theorem freeBosonBulk_I3_pos : 0 < freeBosonBulk.I3 :=
  Real.log_pos (by have := sewM_nonneg; linarith)

/-! ### The boundary flow -/

/-- **The model boundary flow** for `freeBosonBulk`: a conformal boundary with `z_B = 1`.
The closed-channel states are `ψt β u = ∑ₛ e^{-πu Δ(s)} |s, false⟩` (independent of `β`), the
strip spectrum is `openEnergy s / L`, `s : St`; the open/closed duality (6) is the modular
invariance of `θ₃/η`.  Every field is proved (see the module docstring for the list). -/
noncomputable def freeBosonFlow : BoundaryFlow freeBosonBulk where
  ψt := fun _ u => bdyVec u
  ψt_semigroup := fun _ _ _ _ hu hs => (expNegD_bdyVec hu hs).symm
  κ := fun _ => St
  κ_nonempty := fun _ => ⟨stVac⟩
  E := fun L s => openEnergy s / L
  summable_gibbs := fun _ _ hL hβ => summable_strip hL hβ
  open_closed := fun _ _ hL hβ => stripZ_duality hL hβ
  zB_differentiable := by
    intro β _
    exact differentiableAt_const _
  g_theorem := by
    change ConcaveOn ℝ (Set.Ioi 0)
      (fun T : ℝ => -T * Real.log ‖⟪stdBasis (St × Bool) (stVac, false), bdyVec 1⟫_ℂ‖)
    simp only [inner_vac_bdyVec one_pos, norm_one, Real.log_one, mul_zero]
    exact concaveOn_const 0 (convex_Ioi 0)
  qei := fun _ _ hL hβ => qei_strip hL hβ
  rp := fun _ _ _ hu v => rp_bdyVec hu v
  mobius := fun _ _ _ hu => mobius_bdyVec hu

/-- The closed-channel states of the model. -/
theorem freeBosonFlow_ψt (β u : ℝ) : freeBosonFlow.ψt β u = bdyVec u := rfl

/-- The strip partition function of the model: `Z(L, β) = ∑ₛ e^{-β openEnergy(s)/L}`. -/
theorem Zstrip_freeBoson (L β : ℝ) :
    freeBosonFlow.Zstrip L β = ∑' s : St, Real.exp (-(β * (openEnergy s / L))) := rfl

/-- The boundary partition function of the model is `z_B(β) = 1`: a conformal boundary with
`g = 1`. -/
@[simp] theorem zB_freeBoson (β : ℝ) : freeBosonFlow.zB β = 1 := by
  change ‖⟪stdBasis (St × Bool) (stVac, false), bdyVec 1⟫_ℂ‖ = 1
  rw [inner_vac_bdyVec one_pos, norm_one]

/-- The boundary entropy of the model vanishes: `s_B(T) = log g = 0`. -/
theorem sB_freeBoson {T : ℝ} (hT : 0 < T) : freeBosonFlow.sB T = 0 := by
  rw [freeBosonFlow.sB_of_conformal (g := 1) (fun β _ => zB_freeBoson β) hT, Real.log_one]

/-- The residual entropy of the model vanishes: `s_B(0) = 0`. -/
theorem s0_freeBoson : freeBosonFlow.s0 = 0 := by
  have h1 := freeBosonFlow.tendsto_sB
  have h2 : Tendsto freeBosonFlow.sB (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact (sB_freeBoson hT).symm
  exact tendsto_nhds_unique h1 h2

/-- The main bound (3) in the model, `s_B(T) ≥ -I⁽³⁾(1/2) - c`, reads `0 ≥ -log (3 + M) - 1`;
it holds with strict inequality. -/
theorem main_bound_freeBoson {T : ℝ} (hT : 0 < T) :
    -freeBosonBulk.I3 - freeBosonBulk.c < freeBosonFlow.sB T := by
  rw [sB_freeBoson hT, freeBosonBulk_c]
  have := freeBosonBulk_I3_pos
  linarith

/-- The mean scaling dimension of the closed-channel state of the model:
`⟨D⟩_{ψ_u} = ∑ₛ Δ(s) e^{-2πuΔ(s)} / ∑ₛ e^{-2πuΔ(s)}`. -/
theorem meanD_freeBoson {u : ℝ} (hu : 0 < u) (β : ℝ) :
    freeBosonFlow.meanD β u
      = (∑' s : St, closedDim s * Real.exp (-(2 * π * u * closedDim s)))
        / ∑' s : St, Real.exp (-(2 * π * u * closedDim s)) := by
  change (∑' i, bulkDim i * ‖⟪stdBasis (St × Bool) i, bdyVec u⟫_ℂ‖ ^ 2) / ‖bdyVec u‖ ^ 2 = _
  rw [tsum_energy_bdyVec hu, norm_sq_bdyVec hu]

/-- **The closed-channel state of the model has excited components**: `⟨D⟩_{ψ_u} > 0` for every
aspect ratio `u > 0` (and every `β`).  In particular the model is not of the degenerate kind
`ψ_u ∝ |0⟩` forced by `c = 0`. -/
theorem meanD_freeBoson_pos {β u : ℝ} (hu : 0 < u) : 0 < freeBosonFlow.meanD β u := by
  rw [meanD_freeBoson hu]
  refine div_pos (tsum_closedDim_mul_exp_pos hu) ?_
  rw [← norm_sq_bdyVec hu]
  have := one_lt_norm_sq_bdyVec hu
  linarith

/-- For `u ≤ 0` the closed-channel state is not normalisable, `ψt β u` is the junk value `0`, and
`meanD β u = 0`: the hypothesis `0 < u` of `meanD_freeBoson_pos` cannot be dropped. -/
theorem meanD_freeBoson_of_nonpos {u : ℝ} (hu : u ≤ 0) (β : ℝ) :
    freeBosonFlow.meanD β u = 0 := by
  change (∑' i, bulkDim i * ‖⟪stdBasis (St × Bool) i, bdyVec u⟫_ℂ‖ ^ 2) / ‖bdyVec u‖ ^ 2 = 0
  rw [bdyVec_of_nonpos hu]
  simp

/-- The vacuum amplitude of Eq. (7) in the model: `a₀(u) = 1 / ‖e^{-πuD}|B⟩‖`. -/
theorem a0_freeBoson (β u : ℝ) : freeBosonFlow.a0 β u = 1 / ‖bdyVec u‖ := by
  rw [BoundaryFlow.a0, zB_freeBoson]
  rfl

/-- The vacuum fraction of the closed-channel state is strictly less than one: `a₀(u) < 1`. -/
theorem a0_freeBoson_lt_one {u : ℝ} (hu : 0 < u) (β : ℝ) : freeBosonFlow.a0 β u < 1 := by
  have h := one_lt_norm_sq_bdyVec hu
  have h1 : 1 < ‖bdyVec u‖ := by
    by_contra hcon
    have h2 : ‖bdyVec u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (not_lt.1 hcon)
    linarith
  rw [a0_freeBoson, div_lt_one (by linarith)]
  exact h1

/-- Eq. (12) in the model: the general bound `⟨D⟩_{ψ_u} ≤ (c/12) (1 + 1/(4u²))` of
`BoundaryFlow.meanD_le` gives the inequality
`∑ₛ Δ(s) e^{-2πuΔ(s)} / ∑ₛ e^{-2πuΔ(s)} ≤ (1/12) (1 + 1/(4u²))` for the free-boson spectrum
`Δ(m, o) = m² + 2 level o`. -/
theorem meanD_freeBoson_le {u : ℝ} (hu : 0 < u) :
    (∑' s : St, closedDim s * Real.exp (-(2 * π * u * closedDim s)))
        / ∑' s : St, Real.exp (-(2 * π * u * closedDim s))
      ≤ 1 / 12 * (1 + 1 / (4 * u ^ 2)) := by
  have h := freeBosonFlow.meanD_le (β := 1) one_pos hu
  rwa [meanD_freeBoson hu, freeBosonBulk_c] at h

/-! ### The twist data -/

namespace FreeBoson

/-- The coefficients `(a)ₙ/n!` of the binomial series of `(1 - x)^{-a}` are nonnegative for
`a > 0`. -/
theorem multichoose_nonneg {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 ≤ Ring.multichoose a n := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  have h2 := ascPochhammer_pos n a ha
  have h3 : (0 : ℝ) < n.factorial := by positivity
  rw [← h] at h2
  exact ((mul_pos_iff_of_pos_left h3).1 h2).le

/-- The binomial series `(1 - x)^{-a} = ∑ₙ (a)ₙ/n! xⁿ` for `|x| < 1` (Mathlib's
`Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero` as a `HasSum`). -/
theorem hasSum_one_div_one_sub_rpow (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => Ring.multichoose a n * x ^ n) (1 / (1 - x) ^ a) := by
  have hx' : x ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [eNorm_eq_nnNorm, ← NNReal.coe_lt_coe] using hx
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum hx'
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at h
  simpa only [Ring.multichoose_eq] using h

/-- The coefficient `B = 2^{4/9} ((3 + M)² - 2^{4/9})` of the power `x^{4/9}` in `twistG`; it is
fixed by the normalisation `twistG (1/2) = e^{2I⁽³⁾(1/2)} = (3 + M)²`. -/
noncomputable def twistB : ℝ :=
  (2 : ℝ) ^ ((4 : ℝ) / 9) * ((3 + sewM) ^ 2 - (2 : ℝ) ^ ((4 : ℝ) / 9))

/-- `B ≥ 0`. -/
theorem twistB_nonneg : 0 ≤ twistB := by
  have h1 : (2 : ℝ) ^ ((4 : ℝ) / 9) ≤ 2 := by
    calc (2 : ℝ) ^ ((4 : ℝ) / 9) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h2 := sewM_nonneg
  have h3 : (0 : ℝ) < (2 : ℝ) ^ ((4 : ℝ) / 9) := by positivity
  unfold twistB
  refine mul_nonneg h3.le ?_
  nlinarith

/-- The function `e^{2I(x)} = (1 - x)^{-4/9} + B x^{4/9}` of the vacuum-normalised model twist
data `freeBosonTwistVac`: the first term is the solution `(1 - x)^{-2Δ}` of the crossing equation
with `Δ = 2c/9 = 2/9` that starts with the vacuum contribution `1`, the second one is a crossing
symmetric correction. -/
noncomputable def twistG (x : ℝ) : ℝ :=
  1 / (1 - x) ^ ((4 : ℝ) / 9) + twistB * x ^ ((4 : ℝ) / 9)

/-- The normalisation at the symmetric cross ratio: `twistG (1/2) = (3 + M)²`. -/
theorem twistG_half : twistG (1 / 2) = (3 + sewM) ^ 2 := by
  unfold twistG twistB
  have h3 : (0 : ℝ) < (2 : ℝ) ^ ((4 : ℝ) / 9) := by positivity
  have e1 : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  have e2 : (1 : ℝ) / 2 = 2⁻¹ := by norm_num
  rw [e1, e2, Real.inv_rpow zero_le_two]
  field_simp
  ring

/-- The vacuum contribution: `twistG 0 = 1`. -/
theorem twistG_zero : twistG 0 = 1 := by
  unfold twistG
  rw [sub_zero, Real.one_rpow, Real.zero_rpow (by norm_num), mul_zero, add_zero, div_one]

/-- `twistG x ≥ 1` on `[0, 1)`. -/
theorem one_le_twistG {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 1 ≤ twistG x := by
  unfold twistG
  have h1 : 0 < 1 - x := by linarith
  have h2 : (1 - x) ^ ((4 : ℝ) / 9) ≤ 1 := Real.rpow_le_one h1.le (by linarith) (by norm_num)
  have h3 : 0 < (1 - x) ^ ((4 : ℝ) / 9) := Real.rpow_pos_of_pos h1 _
  have h4 : 1 ≤ 1 / (1 - x) ^ ((4 : ℝ) / 9) := by
    rw [le_div_iff₀ h3]
    simpa using h2
  have h5 : 0 ≤ twistB * x ^ ((4 : ℝ) / 9) := mul_nonneg twistB_nonneg (Real.rpow_nonneg hx0 _)
  linarith

/-- Crossing for `twistG`: `(1 - x)^{4/9} G(x) = x^{4/9} G(1 - x)`. -/
theorem twistG_cross {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    twistG x * (1 - x) ^ ((4 : ℝ) / 9) = twistG (1 - x) * x ^ ((4 : ℝ) / 9) := by
  have h1 : 0 < 1 - x := by linarith
  have hp : 0 < x ^ ((4 : ℝ) / 9) := Real.rpow_pos_of_pos hx0 _
  have hq : 0 < (1 - x) ^ ((4 : ℝ) / 9) := Real.rpow_pos_of_pos h1 _
  unfold twistG
  rw [sub_sub_cancel]
  field_simp

/-- `twistG` is continuous at `x = 0`. -/
theorem continuousAt_twistG_zero : ContinuousAt twistG 0 := by
  unfold twistG
  have h1 : ContinuousAt (fun x : ℝ => (1 - x) ^ ((4 : ℝ) / 9)) 0 :=
    ContinuousAt.rpow_const (continuousAt_const.sub continuousAt_id) (Or.inr (by norm_num))
  have h2 : ContinuousAt (fun x : ℝ => x ^ ((4 : ℝ) / 9)) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
  exact (continuousAt_const.div h1 (by simp)).add (continuousAt_const.mul h2)

end FreeBoson

/-- **The model twist data** for `freeBosonBulk`: `I3fun x = I⁽³⁾(1/2) + (2/9) log (2x)`, i.e.
`e^{2 I3fun x} = e^{2I⁽³⁾(1/2)} 2^{4/9} x^{4/9}` is a single power of `x` with a positive
coefficient, and crossing holds with `c = 1`.  (A mathematical inhabitant: this function is
negative for small `x` and is not claimed to be the mutual information of the free boson.) -/
noncomputable def freeBosonTwist : TwistData freeBosonBulk where
  I3fun := fun x => Real.log (3 + sewM) + 2 / 9 * Real.log (2 * x)
  I3fun_half := by
    change Real.log (3 + sewM) + 2 / 9 * Real.log (2 * (1 / 2)) = Real.log (3 + sewM)
    norm_num
  σ := Unit
  coeff := fun _ => Real.exp (2 * Real.log (3 + sewM)) * (2 : ℝ) ^ ((4 : ℝ) / 9)
  expo := fun _ => 4 / 9
  coeff_nonneg := fun _ => by positivity
  expansion := by
    intro x hx0 _
    have e : Real.exp (2 * (Real.log (3 + sewM) + 2 / 9 * Real.log (2 * x)))
        = Real.exp (2 * Real.log (3 + sewM)) * (2 : ℝ) ^ ((4 : ℝ) / 9) * x ^ ((4 : ℝ) / 9) := by
      rw [mul_assoc, ← Real.mul_rpow zero_le_two hx0.le,
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * x), ← Real.exp_add]
      congr 1
      ring
    rw [e]
    exact hasSum_unique _
  crossing := by
    intro x hx0 hx1
    change Real.log (3 + sewM) + 2 / 9 * Real.log (2 * x)
        - (Real.log (3 + sewM) + 2 / 9 * Real.log (2 * (1 - x)))
      = 2 * 1 / 9 * Real.log (x / (1 - x))
    have h1 : (0 : ℝ) < 1 - x := by linarith
    rw [Real.log_mul two_ne_zero hx0.ne', Real.log_mul two_ne_zero h1.ne',
      Real.log_div hx0.ne' h1.ne']
    ring

/-- For the model twist data the tangent bound `I⁽³⁾(x) ≥ I⁽³⁾(1/2) + (2c/9) log (2x)` behind the
second line of Eq. (3) (`TwistData.tangent_bound`) is an equality. -/
theorem freeBosonTwist_I3fun (x : ℝ) :
    freeBosonTwist.I3fun x
      = freeBosonBulk.I3 + 2 * freeBosonBulk.c / 9 * Real.log (2 * x) := by
  change Real.log (3 + sewM) + 2 / 9 * Real.log (2 * x)
    = Real.log (3 + sewM) + 2 * 1 / 9 * Real.log (2 * x)
  ring

/-- **Vacuum-normalised model twist data** for `freeBosonBulk`:
`e^{2 I3fun x} = (1 - x)^{-4/9} + B x^{4/9} = 1 + (4/9) x + … + B x^{4/9}`, with
`B = 2^{4/9} ((3 + M)² - 2^{4/9}) ≥ 0`.  The expansion in powers of `x` (the binomial series and
one fractional power) has nonnegative coefficients and starts with the vacuum contribution `1`,
so that, unlike for `freeBosonTwist`, `I3fun x ≥ 0` on `(0, 1)` and `I3fun x → 0` as `x → 0`
(`freeBosonTwistVac_nonneg`, `tendsto_freeBosonTwistVac`), as for a mutual information.
(Still a mathematical inhabitant: it is not claimed to be the mutual information of the free
boson.) -/
noncomputable def freeBosonTwistVac : TwistData freeBosonBulk where
  I3fun := fun x => 1 / 2 * Real.log (twistG x)
  I3fun_half := by
    change 1 / 2 * Real.log (twistG (1 / 2)) = Real.log (3 + sewM)
    rw [twistG_half, Real.log_pow]
    push_cast
    ring
  σ := ℕ ⊕ Unit
  coeff := Sum.elim (fun n => Ring.multichoose ((4 : ℝ) / 9) n) (fun _ => twistB)
  expo := Sum.elim (fun n => (n : ℝ)) (fun _ => 4 / 9)
  coeff_nonneg := by
    rintro (n | _)
    · exact multichoose_nonneg (by norm_num) n
    · exact twistB_nonneg
  expansion := by
    intro x hx0 hx1
    have e : Real.exp (2 * (1 / 2 * Real.log (twistG x))) = twistG x := by
      rw [← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul,
        Real.exp_log (lt_of_lt_of_le one_pos (one_le_twistG hx0.le hx1))]
    rw [e]
    refine HasSum.sum ?_ ?_
    · have h := hasSum_one_div_one_sub_rpow ((4 : ℝ) / 9) (x := x)
        (abs_lt.2 ⟨by linarith, hx1⟩)
      simpa [Function.comp_def] using h
    · simp [Function.comp_def]
  crossing := by
    intro x hx0 hx1
    change 1 / 2 * Real.log (twistG x) - 1 / 2 * Real.log (twistG (1 - x))
      = 2 * 1 / 9 * Real.log (x / (1 - x))
    have h1 : 0 < 1 - x := by linarith
    have hG : 0 < twistG x := lt_of_lt_of_le one_pos (one_le_twistG hx0.le hx1)
    have hG' : 0 < twistG (1 - x) :=
      lt_of_lt_of_le one_pos (one_le_twistG h1.le (by linarith))
    have hp : 0 < x ^ ((4 : ℝ) / 9) := Real.rpow_pos_of_pos hx0 _
    have hq : 0 < (1 - x) ^ ((4 : ℝ) / 9) := Real.rpow_pos_of_pos h1 _
    have h := congrArg Real.log (twistG_cross hx0 hx1)
    rw [Real.log_mul hG.ne' hq.ne', Real.log_mul hG'.ne' hp.ne', Real.log_rpow h1,
      Real.log_rpow hx0] at h
    rw [Real.log_div hx0.ne' h1.ne']
    linarith

/-- The vacuum-normalised model twist data: `I3fun x = ½ log ((1 - x)^{-4/9} + B x^{4/9})`. -/
theorem freeBosonTwistVac_I3fun (x : ℝ) :
    freeBosonTwistVac.I3fun x = 1 / 2 * Real.log (twistG x) := rfl

/-- The vacuum-normalised model twist data is nonnegative on `[0, 1)`. -/
theorem freeBosonTwistVac_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ freeBosonTwistVac.I3fun x := by
  rw [freeBosonTwistVac_I3fun]
  have := Real.log_nonneg (one_le_twistG hx0 hx1)
  positivity

/-- The vacuum-normalised model twist data vanishes in the limit of distant intervals,
`I3fun x → 0` as `x → 0`. -/
theorem tendsto_freeBosonTwistVac : Tendsto freeBosonTwistVac.I3fun (𝓝[>] 0) (𝓝 0) := by
  have h1 : ContinuousAt (fun x => 1 / 2 * Real.log (twistG x)) 0 :=
    continuousAt_const.mul
      (continuousAt_twistG_zero.log (by rw [twistG_zero]; exact one_ne_zero))
  have h2 : Tendsto (fun x => 1 / 2 * Real.log (twistG x)) (𝓝 0) (𝓝 0) := by
    have h3 := h1.tendsto
    simpa [twistG_zero] using h3
  exact h2.mono_left nhdsWithin_le_nhds

/-! ### Joint satisfiability of the hypotheses with `c = 1` -/

/-- **The hypotheses of the paper are jointly satisfiable with central charge `c = 1`**: there is
a bulk theory `𝒞 : BulkCFT` with `c = 1` that carries a boundary flow and twist data. -/
theorem exists_model_c_one :
    ∃ 𝒞 : BulkCFT, 𝒞.c = 1 ∧ Nonempty (BoundaryFlow 𝒞) ∧ Nonempty (TwistData 𝒞) :=
  ⟨freeBosonBulk, rfl, ⟨freeBosonFlow⟩, ⟨freeBosonTwist⟩⟩

/-- A more precise form of `exists_model_c_one`: the hypotheses are jointly satisfiable with
`c = 1` by a boundary flow whose closed-channel state has excited components at every aspect
ratio (`⟨D⟩_{ψ_u} > 0`, `a₀(u) < 1`) and whose boundary entropy is `s_B(T) = 0`, together with
twist data that are nonnegative on `(0, 1)` and vanish as `x → 0`. -/
theorem exists_model_c_one_nondegenerate :
    ∃ (𝒞 : BulkCFT) (F : BoundaryFlow 𝒞) (W : TwistData 𝒞), 𝒞.c = 1 ∧
      (∀ β u : ℝ, 0 < u → 0 < F.meanD β u) ∧ (∀ β u : ℝ, 0 < u → F.a0 β u < 1) ∧
      (∀ T : ℝ, 0 < T → F.sB T = 0) ∧
      (∀ x : ℝ, 0 < x → x < 1 → 0 ≤ W.I3fun x) ∧ Tendsto W.I3fun (𝓝[>] 0) (𝓝 0) :=
  ⟨freeBosonBulk, freeBosonFlow, freeBosonTwistVac, rfl, fun _ _ hu => meanD_freeBoson_pos hu,
    fun β _ hu => a0_freeBoson_lt_one hu β, fun _ hT => sB_freeBoson hT,
    fun _ hx0 hx1 => freeBosonTwistVac_nonneg hx0.le hx1, tendsto_freeBosonTwistVac⟩

end ImpurityBound.Model

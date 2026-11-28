import Mathlib

/-!
# An exact open/closed duality with `c = 1` (module X1)

This file belongs to the *consistency model* of the formalization of

> *Bulk Entanglement Bounds Quantum Impurity Entropy from Below*.

The paper's basic physical input is the open/closed duality of the strip partition function,
Eq. (6):

`Z(L, β) = Tr e^{-β H_BB(L)} = e^{πcL/(6β)} ‖e^{-πLD/β}|B_β⟩‖²`,

with `H_BB(L)` the strip Hamiltonian (the paper assumes "a finite Gibbs trace for every
`L, β > 0`") and `D = L₀ + L̄₀` the bulk dilatation operator (the bulk is "a compact, unitary
conformal field theory (CFT) with a unique vacuum": discrete spectrum of `D`, a single state of
dimension `0`, a gap).  Here we prove, without any hypothesis, that these requirements are met
*exactly* with central charge `c = 1` by the free-boson partition function `θ₃/η`:

* states `St = ℤ × Osc`: a momentum `m : ℤ` and an oscillator state (occupation numbers
  `N₁, N₂, …` of the modes `n = 1, 2, …`, of level `∑ₙ n Nₙ`);
* open-channel energies `openEnergy s / L` with `openEnergy (m, o) = π (m²/2 + level o - 1/24)`
  (the ground-state energy `-π/(24 L)` is the Casimir energy `-πc/(24L)` at `c = 1`, the one
  behind "the ground-state Casimir pressure for identical conformal boundary conditions"
  `-πc/(24L²)` below Eq. (11); `neg_pi_div_le_openEnergy`, `openEnergy_vac`), with finite Gibbs
  trace (`summable_open`);
* closed-channel scaling dimensions `closedDim (m, o) = m² + 2 level o`, with a unique state of
  dimension `0` and gap `1` (`closedDim_eq_zero_iff`, `one_le_closedDim`);
* `open_closed_duality`: for `x = L/β > 0`,
  `∑ₛ e^{-openEnergy s / x} = e^{πx/6} ∑ₛ e^{-2πx closedDim s}`,
  which is Eq. (6) with `c = 1`, `Tr e^{-βH_BB(L)} = ∑ₛ e^{-β openEnergy s / L}` and
  `‖e^{-πxD}|B⟩‖² = ∑ₛ e^{-2πx closedDim s}` for the boundary state `|B⟩ = ∑ₛ |s⟩`.

## Proof

Put `y = 1/(2x)`, so that `q = e^{-π/x} = e^{-2πy}`.  Both sides are values of `θ₃/η` on the
imaginary axis:

* `∑ₛ e^{-2y openEnergy s} = θ₃(iy)/η(iy)` (`tsum_open_eq_thetaIm_div_etaIm`),
* `e^{πy/12} ∑ₛ e^{-πy closedDim s} = θ₃(iy)/η(iy)` (`tsum_closed_eq_thetaIm_div_etaIm`),

where `thetaIm y = ∑ₘ e^{-πym²}` and `etaIm y = e^{-πy/12} ∏ₙ (1 - e^{-2πyn})` are the values at
`iy` of Mathlib's `jacobiTheta` and `ModularForm.eta` (`jacobiTheta_I_mul`, `eta_I_mul`).  The
two displayed identities use the *analytic* generating function of the oscillator levels,
`∑ₒ q^{level o} = ∏_{n ≥ 1} (1 - qⁿ)⁻¹` for `0 ≤ q < 1` (`Osc.tsum_pow_level`), which is proved
here by finite truncations (finitely many modes, bounded occupation numbers) and monotone
convergence.  The duality is then the invariance of `θ₃/η` under `y ↦ 1/y`
(`thetaIm_div_etaIm_inv`), which follows from the two `S`-transformations

* `θ₃(i/y) = √y θ₃(iy)` (`thetaIm_S`; Poisson summation, Mathlib's
  `Real.tsum_exp_neg_mul_int_sq`),
* `η(i/y) = √y η(iy)` (`etaIm_inv`; Mathlib's `ModularForm.eta_comp_eq_csqrt_I_inv`,
  `η(-1/z) = (√i)⁻¹ √z η(z)`, at `z = iy`: the square of the prefactor is `i⁻¹ · iy = y`, and
  both `η(iy)` and `η(i/y)` are positive reals, so no branch of the square root has to be
  tracked),

whose square-root prefactors cancel in the quotient.

## Interface

`Osc`, `Osc.level`, `Osc.vac`, `Osc.level_eq_zero_iff`, `St`, `openEnergy`, `closedDim`,
`neg_pi_div_le_openEnergy`, `closedDim_nonneg`, `closedDim_eq_zero_iff`, `one_le_closedDim`,
`summable_open`, `summable_closed`, `open_closed_duality`.

This file only provides the two spectra and the exact identity between their partition sums; the
Hilbert-space data built on top of them is constructed in `ImpurityBound.Model.FreeBoson`.
-/

open Real Filter Topology Finset

namespace ImpurityBound.Model.FreeBoson

/-! ### Occupation numbers and the partition generating function -/

/-- The level `∑ₙ n Nₙ` of a configuration of occupation numbers; the occupation number `Nₙ` of
the mode `n = i + 1` is stored at the index `i`. -/
def occLevel (o : ℕ →₀ ℕ) : ℕ := o.sum fun i k => (i + 1) * k

/-- The level vanishes only for the empty configuration. -/
theorem occLevel_eq_zero_iff (o : ℕ →₀ ℕ) : occLevel o = 0 ↔ o = 0 := by
  unfold occLevel Finsupp.sum
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    refine Finsupp.ext fun i => ?_
    by_contra hi
    have := h i (Finsupp.mem_support_iff.2 hi)
    simp at this
    exact hi this
  · rintro rfl i hi
    simp at hi

/-- `q^{level}` is the product over the modes of `(q^n)^{Nₙ}`. -/
theorem pow_occLevel (q : ℝ) (o : ℕ →₀ ℕ) {s : Finset ℕ} (h : o.support ⊆ s) :
    q ^ occLevel o = ∏ i ∈ s, (q ^ (i + 1)) ^ (o i) := by
  unfold occLevel
  rw [Finsupp.sum_of_support_subset _ h _ (by simp), ← Finset.prod_pow_eq_pow_sum]
  simp_rw [pow_mul]

/-- Finite truncation of the generating function: for the configurations with modes in `s` and
all occupation numbers `< K`, the sum of `q^{level}` is a finite product of finite geometric
sums. -/
theorem sum_box (q : ℝ) (s : Finset ℕ) (K : ℕ) :
    ∑ o ∈ s.finsupp (fun _ => range K), q ^ occLevel o
      = ∏ i ∈ s, ∑ k ∈ range K, (q ^ (i + 1)) ^ k := by
  classical
  have h1 : ∀ o ∈ s.finsupp (fun _ => range K),
      q ^ occLevel o = ∏ i ∈ s, (q ^ (i + 1)) ^ (o i) := fun o ho =>
    pow_occLevel q o (Finset.mem_finsupp_iff.1 ho).1
  rw [Finset.sum_congr rfl h1, Finset.finsupp, Finset.sum_map, Finset.prod_sum]
  refine Finset.sum_congr (by congr!) fun p _ => ?_
  rw [← Finset.prod_attach s]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [Finsupp.indicator_of_mem x.2]

section GenFun

variable {q : ℝ}

private theorem one_sub_pow_pos (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) : 0 < 1 - q ^ (n + 1) := by
  have : q ^ (n + 1) < 1 := pow_lt_one₀ h0 h1 (by simp)
  linarith

private theorem one_sub_pow_le_one (h0 : 0 ≤ q) (n : ℕ) : 1 - q ^ (n + 1) ≤ 1 := by
  have : 0 ≤ q ^ (n + 1) := pow_nonneg h0 _
  linarith

private theorem exists_hasProd_one_sub_pow (h0 : 0 ≤ q) (h1 : q < 1) :
    ∃ E : ℝ, 0 < E ∧ HasProd (fun n : ℕ => 1 - q ^ (n + 1)) E := by
  have hs : Summable fun n : ℕ => -q ^ (n + 1) :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one h0 h1)).neg
  have hl := Real.summable_log_one_add_of_summable hs
  refine ⟨Real.exp (∑' i : ℕ, Real.log (1 + -q ^ (i + 1))), Real.exp_pos _, ?_⟩
  have := Real.hasProd_of_hasSum_log (f := fun n : ℕ => 1 + -q ^ (n + 1))
    (fun i => by simpa [sub_eq_add_neg] using one_sub_pow_pos h0 h1 i) hl.hasSum
  simpa [sub_eq_add_neg] using this

/-- For `0 ≤ q < 1` the Euler product `∏_{n ≥ 1} (1 - qⁿ)` converges. -/
theorem hasProd_one_sub_pow (h0 : 0 ≤ q) (h1 : q < 1) :
    HasProd (fun n : ℕ => 1 - q ^ (n + 1)) (∏' n : ℕ, (1 - q ^ (n + 1))) := by
  obtain ⟨E, -, hE⟩ := exists_hasProd_one_sub_pow h0 h1
  exact hE.multipliable.hasProd

/-- For `0 ≤ q < 1` the Euler product `∏_{n ≥ 1} (1 - qⁿ)` is positive. -/
theorem tprod_one_sub_pow_pos (h0 : 0 ≤ q) (h1 : q < 1) :
    0 < ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  obtain ⟨E, hpos, hE⟩ := exists_hasProd_one_sub_pow h0 h1
  rwa [hE.tprod_eq]

/-- The Euler product is a lower bound of all its finite partial products. -/
theorem tprod_one_sub_pow_le_prod (h0 : 0 ≤ q) (h1 : q < 1) (s : Finset ℕ) :
    ∏' n : ℕ, (1 - q ^ (n + 1)) ≤ ∏ i ∈ s, (1 - q ^ (i + 1)) := by
  refine Antitone.le_of_tendsto (f := fun s : Finset ℕ => ∏ i ∈ s, (1 - q ^ (i + 1))) ?_
    (hasProd_one_sub_pow h0 h1) s
  intro s t hst
  exact Finset.prod_le_prod_of_subset_of_le_one₀ hst
    (fun i _ => (one_sub_pow_pos h0 h1 i).le) fun i _ _ => one_sub_pow_le_one h0 i

private theorem geom_sum_le_inv (h0 : 0 ≤ q) (h1 : q < 1) (i K : ℕ) :
    ∑ k ∈ range K, (q ^ (i + 1)) ^ k ≤ (1 - q ^ (i + 1))⁻¹ :=
  sum_le_hasSum _ (fun _ _ => pow_nonneg (pow_nonneg h0 _) _)
    (hasSum_geometric_of_lt_one (pow_nonneg h0 _) (pow_lt_one₀ h0 h1 (by simp)))

/-- Every finite partial sum of `∑ₒ q^{level o}` is bounded by `∏ₙ (1 - qⁿ)⁻¹`. -/
theorem sum_pow_occLevel_le (h0 : 0 ≤ q) (h1 : q < 1) (u : Finset (ℕ →₀ ℕ)) :
    ∑ o ∈ u, q ^ occLevel o ≤ (∏' n : ℕ, (1 - q ^ (n + 1)))⁻¹ := by
  classical
  set s : Finset ℕ := u.biUnion fun o => o.support
  set K : ℕ := u.sup (fun o => o.support.sup o) + 1
  have hsub : u ⊆ s.finsupp (fun _ => range K) := by
    intro o ho
    rw [Finset.mem_finsupp_iff]
    refine ⟨Finset.subset_biUnion_of_mem (fun o : ℕ →₀ ℕ => o.support) ho, fun i _ => ?_⟩
    rw [Finset.mem_range]
    by_cases hi : i ∈ o.support
    · have h2 : o i ≤ o.support.sup o := Finset.le_sup (f := o) hi
      have h3 : o.support.sup o ≤ u.sup (fun o' => o'.support.sup o') :=
        Finset.le_sup (f := fun o' : ℕ →₀ ℕ => o'.support.sup o') ho
      exact Nat.lt_succ_of_le (h2.trans h3)
    · rw [Finsupp.notMem_support_iff.1 hi]; exact Nat.succ_pos _
  calc ∑ o ∈ u, q ^ occLevel o
      ≤ ∑ o ∈ s.finsupp (fun _ => range K), q ^ occLevel o :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg h0 _
    _ = ∏ i ∈ s, ∑ k ∈ range K, (q ^ (i + 1)) ^ k := sum_box q s K
    _ ≤ ∏ i ∈ s, (1 - q ^ (i + 1))⁻¹ :=
        Finset.prod_le_prod₀
          (fun i _ => Finset.sum_nonneg fun k _ => pow_nonneg (pow_nonneg h0 _) _)
          fun i _ => geom_sum_le_inv h0 h1 i K
    _ = (∏ i ∈ s, (1 - q ^ (i + 1)))⁻¹ := Finset.prod_inv_distrib _
    _ ≤ (∏' n : ℕ, (1 - q ^ (n + 1)))⁻¹ :=
        inv_anti₀ (tprod_one_sub_pow_pos h0 h1) (tprod_one_sub_pow_le_prod h0 h1 s)

/-- `∑ q^{∑ n Nₙ}` over all finitely supported occupation numbers converges for `0 ≤ q < 1`. -/
theorem summable_pow_occLevel (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable fun o : ℕ →₀ ℕ => q ^ occLevel o :=
  summable_of_sum_le (fun _ => pow_nonneg h0 _) (sum_pow_occLevel_le h0 h1)

/-- The analytic partition generating function: `∑ q^{∑ n Nₙ} = ∏_{n ≥ 1} (1 - qⁿ)⁻¹` for
`0 ≤ q < 1`, the sum being over all finitely supported occupation numbers. -/
theorem tsum_pow_occLevel (h0 : 0 ≤ q) (h1 : q < 1) :
    ∑' o : ℕ →₀ ℕ, q ^ occLevel o = (∏' n : ℕ, (1 - q ^ (n + 1)))⁻¹ := by
  refine le_antisymm ?_ ?_
  · exact Real.tsum_le_of_sum_le (fun _ => pow_nonneg h0 _) (sum_pow_occLevel_le h0 h1)
  · have hbox : ∀ N K : ℕ, ∏ i ∈ range N, ∑ k ∈ range K, (q ^ (i + 1)) ^ k
        ≤ ∑' o : ℕ →₀ ℕ, q ^ occLevel o := fun N K => by
      rw [← sum_box q (range N) K]
      exact (summable_pow_occLevel h0 h1).sum_le_tsum _ fun _ _ => pow_nonneg h0 _
    have hN : ∀ N : ℕ, ∏ i ∈ range N, (1 - q ^ (i + 1))⁻¹
        ≤ ∑' o : ℕ →₀ ℕ, q ^ occLevel o := fun N => by
      refine le_of_tendsto' (f := fun K : ℕ => ∏ i ∈ range N, ∑ k ∈ range K, (q ^ (i + 1)) ^ k)
        (x := atTop) ?_ (hbox N)
      exact tendsto_finsetProd _ fun i _ =>
        (hasSum_geometric_of_lt_one (pow_nonneg h0 _) (pow_lt_one₀ h0 h1 (by simp))).tendsto_sum_nat
    refine le_of_tendsto' (f := fun N : ℕ => ∏ i ∈ range N, (1 - q ^ (i + 1))⁻¹) (x := atTop) ?_ hN
    have := ((hasProd_one_sub_pow h0 h1).tendsto_prod_nat).inv₀ (tprod_one_sub_pow_pos h0 h1).ne'
    simpa [Finset.prod_inv_distrib] using this

end GenFun

/-! ### Oscillator states -/

/-- Oscillator states: finitely supported occupation numbers `N₁, N₂, …` of the modes
`n = 1, 2, …` (the Fock basis of the oscillators of a free boson).  It is a countable type with
a level `∑ₙ n Nₙ` whose generating function is `∑ₒ q^{level o} = ∏_{n ≥ 1} (1 - qⁿ)⁻¹`
(`Osc.tsum_pow_level`). -/
def Osc : Type := ℕ →₀ ℕ

namespace Osc

instance : Countable Osc := inferInstanceAs (Countable (ℕ →₀ ℕ))

instance : DecidableEq Osc := inferInstanceAs (DecidableEq (ℕ →₀ ℕ))

/-- The occupation numbers of an oscillator state: `o.occ i` is the occupation number of the
mode `n = i + 1`. -/
def occ (o : Osc) : ℕ →₀ ℕ := o

/-- The oscillator state with given occupation numbers. -/
def ofOcc (f : ℕ →₀ ℕ) : Osc := f

@[simp] theorem occ_ofOcc (f : ℕ →₀ ℕ) : (ofOcc f).occ = f := rfl

@[simp] theorem ofOcc_occ (o : Osc) : ofOcc o.occ = o := rfl

@[ext] theorem ext {o o' : Osc} (h : ∀ i, o.occ i = o'.occ i) : o = o' := Finsupp.ext h

/-- The level `∑ₙ n Nₙ` of an oscillator state. -/
def level (o : Osc) : ℕ := occLevel o.occ

/-- The oscillator vacuum: all occupation numbers vanish. -/
def vac : Osc := ofOcc 0

instance : Inhabited Osc := ⟨vac⟩

@[simp] theorem occ_vac : vac.occ = 0 := rfl

/-- The level is `∑ₙ n Nₙ` (the mode `n = i + 1` is stored at the index `i`). -/
theorem level_eq_sum (o : Osc) : o.level = o.occ.sum fun i k => (i + 1) * k := rfl

@[simp] theorem level_vac : vac.level = 0 := by
  simp [level, occLevel]

/-- Unique vacuum: the only oscillator state of level `0` is the vacuum. -/
theorem level_eq_zero_iff (o : Osc) : o.level = 0 ↔ o = Osc.vac :=
  occLevel_eq_zero_iff o.occ

/-- Every oscillator state other than the vacuum has level at least `1`. -/
theorem one_le_level {o : Osc} (h : o ≠ vac) : 1 ≤ o.level :=
  Nat.one_le_iff_ne_zero.2 fun h0 => h ((level_eq_zero_iff o).1 h0)

/-- Level of the state with a single quantum in the mode `n = i + 1`. -/
theorem level_single (i k : ℕ) : (ofOcc (Finsupp.single i k)).level = (i + 1) * k := by
  simp [level, occLevel]

/-- `∑ₒ q^{level o}` converges for `0 ≤ q < 1`. -/
theorem summable_pow_level {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable fun o : Osc => q ^ o.level :=
  summable_pow_occLevel h0 h1

/-- The generating function of the oscillator levels is the partition generating function:
`∑ₒ q^{level o} = ∏_{n ≥ 1} (1 - qⁿ)⁻¹` for `0 ≤ q < 1`. -/
theorem tsum_pow_level {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    ∑' o : Osc, q ^ o.level = (∏' n : ℕ, (1 - q ^ (n + 1)))⁻¹ :=
  tsum_pow_occLevel h0 h1

end Osc

/-! ### The theta function and the eta function on the imaginary axis -/

/-- The Gaussian series `∑_{m ∈ ℤ} e^{-am²}` converges for `a > 0`. -/
theorem summable_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable fun m : ℤ => Real.exp (-(a * (m : ℝ) ^ 2)) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (div_pos ha Real.pi_pos) 0
  refine h.congr fun m => ?_
  have : -π * (a / π * (m : ℝ) ^ 2 - 2 * 0 * |(m : ℝ)|) = -(a * (m : ℝ) ^ 2) := by
    field_simp; ring
  rw [pow_zero, one_mul, Int.cast_abs, this]

/-- The Jacobi theta function on the imaginary axis: `θ₃(iy) = ∑_{m ∈ ℤ} e^{-πym²}`. -/
noncomputable def thetaIm (y : ℝ) : ℝ := ∑' m : ℤ, Real.exp (-(π * y * (m : ℝ) ^ 2))

/-- `thetaIm y` is the value of Mathlib's Jacobi theta function `jacobiTheta` at `iy`. -/
theorem jacobiTheta_I_mul (y : ℝ) : jacobiTheta (Complex.I * y) = (thetaIm y : ℂ) := by
  unfold jacobiTheta thetaIm
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The `S`-transformation of `θ₃` on the imaginary axis (Poisson summation):
`θ₃(iy) = y^{-1/2} θ₃(i/y)`. -/
theorem thetaIm_S {y : ℝ} (hy : 0 < y) : thetaIm y = (√y)⁻¹ * thetaIm y⁻¹ := by
  have h := Real.tsum_exp_neg_mul_int_sq hy
  rw [← Real.sqrt_eq_rpow, one_div] at h
  unfold thetaIm
  simpa only [neg_mul, neg_div, div_eq_mul_inv] using h

/-- The Dedekind eta function on the imaginary axis:
`η(iy) = e^{-πy/12} ∏_{n ≥ 1} (1 - e^{-2πyn})`. -/
noncomputable def etaIm (y : ℝ) : ℝ :=
  Real.exp (-(π * y / 12)) * ∏' n : ℕ, (1 - Real.exp (-(2 * π * y)) ^ (n + 1))

private theorem exp_neg_lt_one {a : ℝ} (ha : 0 < a) : Real.exp (-a) < 1 := by
  simpa using Real.exp_lt_exp.2 (neg_lt_zero.2 ha)

/-- `η(iy) > 0` for `y > 0`. -/
theorem etaIm_pos {y : ℝ} (hy : 0 < y) : 0 < etaIm y :=
  mul_pos (Real.exp_pos _)
    (tprod_one_sub_pow_pos (Real.exp_pos _).le (exp_neg_lt_one (by positivity)))

/-- `etaIm y` is the value of Mathlib's Dedekind eta function at `iy`. -/
theorem eta_I_mul {y : ℝ} (hy : 0 < y) : ModularForm.eta (Complex.I * y) = (etaIm y : ℂ) := by
  have h0 : 0 ≤ Real.exp (-(2 * π * y)) := (Real.exp_pos _).le
  have h1 : Real.exp (-(2 * π * y)) < 1 := exp_neg_lt_one (by positivity)
  have hq : Function.Periodic.qParam 24 (Complex.I * y)
      = ((Real.exp (-(π * y / 12)) : ℝ) : ℂ) := by
    unfold Function.Periodic.qParam
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hq1 : Function.Periodic.qParam 1 (Complex.I * y)
      = ((Real.exp (-(2 * π * y)) : ℝ) : ℂ) := by
    unfold Function.Periodic.qParam
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hterm : ∀ n : ℕ, 1 - ModularForm.eta_q n (Complex.I * y)
      = Complex.ofRealHom (1 - Real.exp (-(2 * π * y)) ^ (n + 1)) := by
    intro n
    unfold ModularForm.eta_q
    rw [hq1]
    simp
  have hprod := (hasProd_one_sub_pow h0 h1).map Complex.ofRealHom Complex.continuous_ofReal
  unfold ModularForm.eta etaIm
  rw [hq, tprod_congr hterm, Complex.ofReal_mul]
  congr 1
  exact hprod.tprod_eq

private theorem sq_csqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simp [Complex.sqrt]

/-- The `S`-transformation of `η` on the imaginary axis: `η(i/y) = √y η(iy)`.  Deduced from
Mathlib's `η(-1/z) = (√i)⁻¹ √z η(z)` at `z = iy` by squaring: both sides are positive reals. -/
theorem etaIm_inv {y : ℝ} (hy : 0 < y) : etaIm y⁻¹ = √y * etaIm y := by
  have hz : (Complex.I * y) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simp [UpperHalfPlane.upperHalfPlaneSet, hy]
  have h := ModularForm.eta_comp_eq_csqrt_I_inv hz
  simp only [Function.comp, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have hinv : (-1 : ℂ) / (Complex.I * y) = Complex.I * ((y⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
    field_simp
    rw [Complex.I_sq]
  rw [hinv, eta_I_mul (inv_pos.2 hy), eta_I_mul hy] at h
  have hsq : ((etaIm y⁻¹ ^ 2 : ℝ) : ℂ) = ((y * etaIm y ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [h, mul_pow, mul_pow, inv_pow, sq_csqrt, sq_csqrt]
    field_simp
  have hsq' := Complex.ofReal_injective hsq
  have hpos1 := etaIm_pos (inv_pos.2 hy)
  have hpos2 := etaIm_pos hy
  rw [← Real.sqrt_sq hpos1.le, hsq', Real.sqrt_mul hy.le, Real.sqrt_sq hpos2.le]

/-- Modular invariance of the `c = 1` character on the imaginary axis:
`θ₃(i/y)/η(i/y) = θ₃(iy)/η(iy)`.  The two square-root prefactors cancel. -/
theorem thetaIm_div_etaIm_inv {y : ℝ} (hy : 0 < y) :
    thetaIm y⁻¹ / etaIm y⁻¹ = thetaIm y / etaIm y := by
  have h1 : √y ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have h2 : etaIm y ≠ 0 := (etaIm_pos hy).ne'
  rw [thetaIm_S hy, etaIm_inv hy]
  field_simp

/-! ### States, open-channel energies and closed-channel dimensions -/

/-- States: a momentum `m : ℤ` and an oscillator state. -/
abbrev St : Type := ℤ × Osc

/-- Open-channel energies in units of `1/L`: `π (m²/2 + level - 1/24)`. -/
noncomputable def openEnergy (s : St) : ℝ := π * ((s.1 : ℝ) ^ 2 / 2 + s.2.level - 1 / 24)

/-- Closed-channel scaling dimensions `m² + 2 level`. -/
noncomputable def closedDim (s : St) : ℝ := (s.1 : ℝ) ^ 2 + 2 * s.2.level

/-- The open-channel ground state has the `c = 1` Casimir energy `-π/24` (in units of `1/L`). -/
@[simp] theorem openEnergy_vac : openEnergy (0, Osc.vac) = -(π / 24) := by
  simp [openEnergy]; ring

/-- The closed-channel vacuum has dimension `0`. -/
@[simp] theorem closedDim_vac : closedDim (0, Osc.vac) = 0 := by
  simp [closedDim]

/-- The lightest non-vacuum closed-channel state `(m, o) = (1, vac)` has dimension `1`: the gap
bound `one_le_closedDim` is attained, and the closed-channel spectrum is not just the vacuum. -/
theorem closedDim_one_vac : closedDim (1, Osc.vac) = 1 := by
  simp [closedDim]

/-- The open-channel spectrum is bounded below by the `c = 1` Casimir energy `-π/24` (in units
of `1/L`). -/
theorem neg_pi_div_le_openEnergy (s : St) : -(π / 24) ≤ openEnergy s := by
  have h : 0 ≤ π * ((s.1 : ℝ) ^ 2 / 2 + s.2.level) := by positivity
  unfold openEnergy
  linarith

/-- Closed-channel scaling dimensions are nonnegative (unitarity). -/
theorem closedDim_nonneg (s : St) : 0 ≤ closedDim s := by
  unfold closedDim
  positivity

/-- Unique vacuum in the closed channel: the only state of dimension `0` is `(0, vac)`. -/
theorem closedDim_eq_zero_iff (s : St) : closedDim s = 0 ↔ s = (0, Osc.vac) := by
  constructor
  · intro h
    unfold closedDim at h
    have h1 : 0 ≤ (s.1 : ℝ) ^ 2 := sq_nonneg _
    have h2 : (0 : ℝ) ≤ s.2.level := Nat.cast_nonneg _
    have h3 : (s.1 : ℝ) ^ 2 = 0 := by linarith
    have h4 : (s.2.level : ℝ) = 0 := by linarith
    have h5 : s.1 = 0 := by exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.1 h3
    have h6 : s.2 = Osc.vac := (Osc.level_eq_zero_iff s.2).1 (by exact_mod_cast h4)
    exact Prod.ext h5 h6
  · rintro rfl
    exact closedDim_vac

/-- The closed-channel gap: every state other than the vacuum has dimension at least `1`. -/
theorem one_le_closedDim (s : St) (hs : s ≠ (0, Osc.vac)) : 1 ≤ closedDim s := by
  unfold closedDim
  have h2 : (0 : ℝ) ≤ s.2.level := Nat.cast_nonneg _
  by_cases hm : s.1 = 0
  · have ho : s.2 ≠ Osc.vac := fun h => hs (Prod.ext hm h)
    have h3 : (1 : ℝ) ≤ s.2.level := by exact_mod_cast Osc.one_le_level ho
    have h1 : 0 ≤ (s.1 : ℝ) ^ 2 := sq_nonneg _
    linarith
  · have h0 : 0 < s.1 ^ 2 := by positivity
    have h1 : (1 : ℤ) ≤ s.1 ^ 2 := by omega
    have h1' : (1 : ℝ) ≤ (s.1 : ℝ) ^ 2 := by exact_mod_cast h1
    linarith

/-- The Boltzmann weight of an open-channel state factorizes. -/
theorem exp_neg_mul_openEnergy (t : ℝ) (s : St) :
    Real.exp (-(t * openEnergy s)) = Real.exp (t * π / 24) *
      (Real.exp (-(t * π / 2 * (s.1 : ℝ) ^ 2)) * Real.exp (-(t * π)) ^ s.2.level) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold openEnergy
  ring

/-- The weight of a closed-channel state factorizes. -/
theorem exp_neg_mul_closedDim (t : ℝ) (s : St) :
    Real.exp (-(t * closedDim s))
      = Real.exp (-(t * (s.1 : ℝ) ^ 2)) * Real.exp (-(2 * t)) ^ s.2.level := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  unfold closedDim
  ring

/-- The double series over momenta and oscillator states converges. -/
theorem summable_gauss_mul_pow_level {a q : ℝ} (ha : 0 < a) (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable fun s : St => Real.exp (-(a * (s.1 : ℝ) ^ 2)) * q ^ s.2.level :=
  Summable.mul_of_nonneg (f := fun m : ℤ => Real.exp (-(a * (m : ℝ) ^ 2)))
    (g := fun o : Osc => q ^ o.level) (summable_exp_neg_mul_int_sq ha)
    (Osc.summable_pow_level h0 h1) (fun _ => (Real.exp_pos _).le) fun _ => pow_nonneg h0 _

/-- The sum over states factorizes into a theta series and the partition generating function. -/
theorem tsum_gauss_mul_pow_level {a q : ℝ} (ha : 0 < a) (h0 : 0 ≤ q) (h1 : q < 1) :
    ∑' s : St, Real.exp (-(a * (s.1 : ℝ) ^ 2)) * q ^ s.2.level
      = (∑' m : ℤ, Real.exp (-(a * (m : ℝ) ^ 2))) * (∏' n : ℕ, (1 - q ^ (n + 1)))⁻¹ := by
  rw [← Osc.tsum_pow_level h0 h1]
  exact (Summable.tsum_mul_tsum (f := fun m : ℤ => Real.exp (-(a * (m : ℝ) ^ 2)))
    (g := fun o : Osc => q ^ o.level) (summable_exp_neg_mul_int_sq ha)
    (Osc.summable_pow_level h0 h1) (summable_gauss_mul_pow_level ha h0 h1)).symm

/-- Finite Gibbs trace in the open channel, for every positive inverse temperature. -/
theorem summable_open {t : ℝ} (ht : 0 < t) :
    Summable (fun s : St => Real.exp (-(t * openEnergy s))) := by
  have h := (summable_gauss_mul_pow_level (a := t * π / 2) (q := Real.exp (-(t * π)))
    (by positivity) (Real.exp_pos _).le (exp_neg_lt_one (by positivity))).mul_left
    (Real.exp (t * π / 24))
  exact h.congr fun s => (exp_neg_mul_openEnergy t s).symm

/-- The closed-channel sum converges for every positive propagation length. -/
theorem summable_closed {t : ℝ} (ht : 0 < t) :
    Summable (fun s : St => Real.exp (-(t * closedDim s))) := by
  have h := summable_gauss_mul_pow_level (a := t) (q := Real.exp (-(2 * t)))
    ht (Real.exp_pos _).le (exp_neg_lt_one (by positivity))
  exact h.congr fun s => (exp_neg_mul_closedDim t s).symm

/-- The open-channel partition sum is the character `θ₃/η` on the imaginary axis:
`∑ₛ e^{-2y ε(s)} = θ₃(iy)/η(iy)` (nome `q = e^{-2πy}`). -/
theorem tsum_open_eq_thetaIm_div_etaIm {y : ℝ} (hy : 0 < y) :
    ∑' s : St, Real.exp (-(2 * y * openEnergy s)) = thetaIm y / etaIm y := by
  have e1 : Real.exp (2 * y * π / 24) = (Real.exp (-(π * y / 12)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have e2 : 2 * y * π / 2 = π * y := by ring
  have e3 : 2 * y * π = 2 * π * y := by ring
  have hA : Real.exp (-(π * y / 12)) ≠ 0 := (Real.exp_pos _).ne'
  have hP : ∏' n : ℕ, (1 - Real.exp (-(2 * π * y)) ^ (n + 1)) ≠ 0 :=
    (tprod_one_sub_pow_pos (Real.exp_pos _).le (exp_neg_lt_one (by positivity))).ne'
  simp_rw [exp_neg_mul_openEnergy, tsum_mul_left]
  rw [tsum_gauss_mul_pow_level (by positivity) (Real.exp_pos _).le
    (exp_neg_lt_one (by positivity)), e1, e2, e3]
  unfold thetaIm etaIm
  field_simp

/-- The closed-channel sum, with the Casimir factor, is the same character:
`e^{πy/12} ∑ₛ e^{-πy Δ(s)} = θ₃(iy)/η(iy)`. -/
theorem tsum_closed_eq_thetaIm_div_etaIm {y : ℝ} (hy : 0 < y) :
    Real.exp (π * y / 12) * ∑' s : St, Real.exp (-(π * y * closedDim s))
      = thetaIm y / etaIm y := by
  have e1 : Real.exp (π * y / 12) = (Real.exp (-(π * y / 12)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have e3 : 2 * (π * y) = 2 * π * y := by ring
  have hA : Real.exp (-(π * y / 12)) ≠ 0 := (Real.exp_pos _).ne'
  have hP : ∏' n : ℕ, (1 - Real.exp (-(2 * π * y)) ^ (n + 1)) ≠ 0 :=
    (tprod_one_sub_pow_pos (Real.exp_pos _).le (exp_neg_lt_one (by positivity))).ne'
  simp_rw [exp_neg_mul_closedDim]
  rw [tsum_gauss_mul_pow_level (by positivity) (Real.exp_pos _).le
    (exp_neg_lt_one (by positivity)), e1, e3]
  unfold thetaIm etaIm
  field_simp

/-- **Open/closed duality with `c = 1`** (Eq. (6) of the paper for the free-boson character):
`∑ₛ e^{-ε(s)/x} = e^{πx/6} ∑ₛ e^{-2πx Δ(s)}` for `x = L/β > 0`.

With strip spectrum `ε(s)/L` and the boundary state `|B⟩ = ∑ₛ |s⟩` in an eigenbasis of `D` with
eigenvalues `Δ(s)`, the left side is `Tr e^{-βH_BB(L)}` and the right side is
`e^{πcL/(6β)} ‖e^{-πLD/β}|B⟩‖²` with `c = 1`.  Both sides equal `θ₃(τ)/η(τ)` at `τ = i/(2x)`,
resp. at `-1/τ = 2ix`. -/
theorem open_closed_duality {x : ℝ} (hx : 0 < x) :
    ∑' s : St, Real.exp (-(openEnergy s / x))
      = Real.exp (π * x / 6) * ∑' s : St, Real.exp (-(2 * π * x * closedDim s)) := by
  have hy : 0 < (2 * x)⁻¹ := by positivity
  have hL : ∑' s : St, Real.exp (-(openEnergy s / x))
      = thetaIm (2 * x)⁻¹ / etaIm (2 * x)⁻¹ := by
    rw [← tsum_open_eq_thetaIm_div_etaIm hy]
    have h : ∀ s : St, Real.exp (-(openEnergy s / x))
        = Real.exp (-(2 * (2 * x)⁻¹ * openEnergy s)) := fun s => by
      congr 2
      field_simp
    exact tsum_congr h
  have hR : Real.exp (π * x / 6) * ∑' s : St, Real.exp (-(2 * π * x * closedDim s))
      = thetaIm (2 * x) / etaIm (2 * x) := by
    rw [← tsum_closed_eq_thetaIm_div_etaIm (by positivity : (0 : ℝ) < 2 * x)]
    have e : π * (2 * x) / 12 = π * x / 6 := by ring
    have h : ∀ s : St, Real.exp (-(π * (2 * x) * closedDim s))
        = Real.exp (-(2 * π * x * closedDim s)) := fun s => by
      congr 2
      ring
    rw [e, tsum_congr h]
  rw [hL, hR, ← thetaIm_div_etaIm_inv (by positivity : (0 : ℝ) < 2 * x)]

end ImpurityBound.Model.FreeBoson

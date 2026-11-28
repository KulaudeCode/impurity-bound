# Blueprint: Lean 4 formalization of "Bulk Entanglement Bounds Quantum Impurity Entropy from Below"

> **Historical design document.**  This file is the working specification that was used while
> the formalization was being written (module by module, with proofs still missing).  The final
> statements, the trust boundary (physical inputs) and the verification procedure are those of
> `README.md` and of the module docstrings; where they differ from this file, this file is out
> of date.  In particular the proofs referred to below as `sorry` skeletons are all complete,
> and the final list of physical inputs is the one in `README.md`.

This file is the working specification of the formalization.  It lists every module, the
statements it must prove, and how the statements correspond to the paper.

## 0. Conventions (binding for every module)

* Lean `v4.36.0`, Mathlib `v4.36.0`.  Every file starts with `import Mathlib`
  (plus imports of other `ImpurityBound.*` modules where the spec says so).
* Everything lives in `namespace ImpurityBound` (sub-namespaces as indicated).
* **No `sorry`, no `admit`, no `axiom`, no `native_decide`, no `unsafe`/`implemented_by`,
  no `opaque` tricks.**  `#print axioms thm` must show only
  `propext`, `Classical.choice`, `Quot.sound`.
* Physical inputs never appear as Lean `axiom`s.  They are hypotheses of theorems or fields of
  structures.  Pure mathematics is proved unconditionally.
* Statements must be *faithful* and *non-vacuous*: no contradictory hypotheses, no rigged
  definitions, no weakening of a claim without saying so in the module docstring.
  If a claim of the paper turns out to be false or needs an extra hypothesis, STOP and report
  precisely (counterexample or the missing hypothesis); do not silently change the statement.
* The interface names listed below are binding (downstream modules use them).  Extra lemmas are
  welcome.  A statement may be strengthened/generalised if the listed form follows trivially;
  say so in the docstring.
* Smooth = `ContDiff ℝ ∞ f` with `open scoped ContDiff` (`∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`).
  Never use `ContDiff ℝ ⊤` (that is analytic `ω` in current Mathlib).
* Inner products: Mathlib convention `⟪x, y⟫_ℂ` is conjugate-linear in `x`, linear in `y`
  (same as the physicists' `⟨x|y⟩`).
* Each module has a module docstring (`/-! ... -/`) stating which sentences/equations of the
  paper it formalizes, and docstrings on the interface theorems.
* Checking: from `/home/user/impurity-bound` run
  `lake env lean ImpurityBound/<Path>.lean` (fast iteration; no output = success) and finally
  `lake build ImpurityBound.<Module.Name>`.  Warnings other than `sorry` are acceptable but
  keep them few.  Use generous timeouts (up to 10 min) for heavy files.
* Do not touch files owned by other modules, the root `ImpurityBound.lean`, `lakefile.toml`,
  or git (no commits).  Scratch experiments go to
  `/tmp/claude-0/-home-user-impurity-bound/aa0bad83-ae52-554e-b9cb-18577b6722a0/scratchpad/<module>/`
  (check them with `lake env lean <abs path>` from the project root).
* The paper is at
  `/tmp/claude-0/-home-user-impurity-bound/aa0bad83-ae52-554e-b9cb-18577b6722a0/scratchpad/paper/impurity_entropy.pdf`
  (9 pages; read the relevant pages with the Read tool).
* Mathlib sources: `.lake/packages/mathlib/Mathlib` (grep them; `exact?`, `apply?`, `simp?`,
  `rw?` in scratch files are useful).

## 1. Trust boundary (what is assumed, what is proved)

The paper is a physics paper.  Its inputs from quantum field theory cannot be derived from
Mathlib; they are made explicit as hypotheses:

| # | Physical input (paper) | Where it enters |
|---|---|---|
| P1 | open/closed duality, Eq. (6); discrete open-channel spectrum with finite Gibbs trace | `BoundaryFlow` |
| P2 | thermal g-theorem: `F_B` concave; `z_B` differentiable [4,5] | `BoundaryFlow` |
| P3 | chiral quantum energy inequality, Eq. (11) [11], and `p = ⟨T_ξξ⟩ + ⟨T_ηη⟩` | `BoundaryFlow` |
| P4 | three-holed-sphere amplitude with norm `≤ exp I⁽³⁾(1/2)`, Eq. (14) + Sec. S3/S4 | `BulkCFT` |
| P5 | reflection positivity of `(v,w) ↦ ⟨ψ_u|P(Θv,w)⟩` | `BoundaryFlow` |
| P6 | vacuum-filled annulus `P(Ω,v) = e^{-πD/3} U e^{-ℓD} v` | `BulkCFT` |
| P7 | Möbius covariance `⟨D⟩_{U†ψ_u} = λ⟨D⟩_{ψ_u}`, Eq. (S2) | `BoundaryFlow` |
| P8 | unique vacuum and bulk gap `Δ₁ > 0` (compactness) | `BulkCFT` |
| P9 | twist-field crossing and positive `x`-expansion of `e^{2I⁽³⁾(x)}` | `TwistData` |
| P10 | compact-boson replica formula (S1), `g_N`, `g_D` (5) | definitions in `CompactBoson` |
| P11 | symmetric-orbifold inputs: (20), (S6), (S7), single-copy Ising loss | hypotheses in `Orbifold` |

Everything else (all deductions, all geometry and numerics of Sec. S4, the theta-function
identities of Sec. S1, the analysis of Secs. S2 and S5, the combinatorics of Sec. S6) is proved.

## 2. Wave-1 modules (independent of each other unless stated)

### M01 `ImpurityBound/Hilbert/Diagonal.lean` — diagonal operators, `e^{-sD}`

```lean
namespace ImpurityBound
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded operator that is diagonal in the Hilbert basis `b` with eigenvalues `f`
(junk value `0` if `f` is unbounded). -/
noncomputable def diagOp (b : HilbertBasis ι ℂ H) (f : ι → ℂ) : H →L[ℂ] H

theorem inner_basis_diagOp (b) {f} (hf : ∃ C, ∀ i, ‖f i‖ ≤ C) (i : ι) (x : H) :
    ⟪b i, diagOp b f x⟫_ℂ = f i * ⟪b i, x⟫_ℂ
theorem diagOp_basis (b) {f} (hf) (i) : diagOp b f (b i) = f i • b i
theorem diagOp_unique (b) {f} (hf) (T : H →L[ℂ] H) (hT : ∀ i, T (b i) = f i • b i) : T = diagOp b f
theorem diagOp_comp (b) {f g} (hf) (hg) :
    (diagOp b f).comp (diagOp b g) = diagOp b (fun i => f i * g i)
theorem diagOp_one (b) : diagOp b (fun _ => (1:ℂ)) = ContinuousLinearMap.id ℂ H
theorem adjoint_diagOp (b) {f} (hf) :
    ContinuousLinearMap.adjoint (diagOp b f) = diagOp b (fun i => (starRingEnd ℂ) (f i))
theorem norm_diagOp_apply_le (b) {f} {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C) (x : H) : ‖diagOp b f x‖ ≤ C * ‖x‖
theorem hasSum_norm_sq_inner (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)                       -- Parseval
theorem hasSum_norm_sq_diagOp (b) {f} (hf) (x : H) :
    HasSum (fun i => ‖f i‖ ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖diagOp b f x‖ ^ 2)

/-- `e^{-sD}` where `D` is diagonal with eigenvalues `Δ` in the basis `b`. -/
noncomputable def expNegD (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ) (s : ℝ) : H →L[ℂ] H :=
  diagOp b (fun i => ((Real.exp (-(s * Δ i)) : ℝ) : ℂ))
-- For `hΔ : ∀ i, 0 ≤ Δ i` and `0 ≤ s`, `0 ≤ t`:
theorem inner_basis_expNegD : ⟪b i, expNegD b Δ s x⟫_ℂ = (Real.exp (-(s * Δ i)) : ℂ) * ⟪b i, x⟫_ℂ
theorem expNegD_zero : expNegD b Δ 0 = ContinuousLinearMap.id ℂ H
theorem expNegD_add : (expNegD b Δ s).comp (expNegD b Δ t) = expNegD b Δ (s + t)
theorem adjoint_expNegD : ContinuousLinearMap.adjoint (expNegD b Δ s) = expNegD b Δ s
theorem inner_expNegD_left : ⟪expNegD b Δ s x, y⟫_ℂ = ⟪x, expNegD b Δ s y⟫_ℂ
theorem norm_expNegD_apply_le : ‖expNegD b Δ s x‖ ≤ ‖x‖
theorem expNegD_apply_eigen (hi : Δ i = 0) : expNegD b Δ s (b i) = b i
theorem hasSum_norm_sq_expNegD :
    HasSum (fun i => Real.exp (-(2 * s * Δ i)) * ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖expNegD b Δ s x‖ ^ 2)
```

### M02 `ImpurityBound/Hilbert/Positivity.lean` — Eqs. (15), (16): Cauchy–Schwarz and Jensen

Paper: paragraph around Eqs. (15)–(16).

```lean
/-- Cauchy–Schwarz for a positive semidefinite sesquilinear form on a complex vector space.
`K` is conjugate-linear in the first and linear in the second argument, and `K v v` is a
nonnegative real for all `v` (Hermitian symmetry is then automatic by polarization: prove it). -/
theorem psd_cauchy_schwarz {V : Type*} [AddCommGroup V] [Module ℂ V] (K : V → V → ℂ)
    (hadd₁ : ∀ u v w, K (u + v) w = K u w + K v w) (hsmul₁ : ∀ (a : ℂ) v w, K (a • v) w = (starRingEnd ℂ) a * K v w)
    (hadd₂ : ∀ u v w, K u (v + w) = K u v + K u w) (hsmul₂ : ∀ (a : ℂ) v w, K v (a • w) = a * K v w)
    (hpos : ∀ v, 0 ≤ (K v v).re ∧ (K v v).im = 0) (v w : V) :
    ‖K v w‖ ^ 2 ≤ (K v v).re * (K w w).re

/-- Eq. (15) + the maximization over `v` in Eq. (16), abstractly.
`P` : two inner holes ↦ outer circle; `Θ` antiunitary reflection; `A` the transfer operator of
the vacuum-filled annulus.  `ψ` need not be normalized. -/
theorem reflection_positivity_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω ψ : H) (hΩ : ‖Ω‖ = 1)
    (Θ : H →ₗᵢ⋆[ℂ] H) (hΘ : Θ Ω = Ω)
    (P : H →ₗ[ℂ] H →ₗ[ℂ] H) (N : ℝ)
    (hP : ∀ φ v w, ‖⟪φ, P v w⟫_ℂ‖ ≤ N * ‖φ‖ * ‖v‖ * ‖w‖)
    (A : H →L[ℂ] H) (hA : ∀ v, P Ω v = A v) (hAΩ : A Ω = Ω)
    (hrp : ∀ v, 0 ≤ (⟪ψ, P (Θ v) v⟫_ℂ).re ∧ (⟪ψ, P (Θ v) v⟫_ℂ).im = 0) :
    (⟪ψ, Ω⟫_ℂ).im = 0 ∧ 0 ≤ (⟪ψ, Ω⟫_ℂ).re ∧
      ‖ContinuousLinearMap.adjoint A ψ‖ ^ 2 ≤ (⟪ψ, Ω⟫_ℂ).re * N * ‖ψ‖

/-- Jensen's inequality for the spectral measure of `D` (Eq. (16)): for a nonzero vector `φ`
with finite energy `∑ Δ_i |⟨b_i,φ⟩|²`,  `‖e^{-sD}φ‖² ≥ ‖φ‖² exp(-2 s ⟨D⟩_φ)`. -/
theorem jensen_spectral {ι H} [...] (b : HilbertBasis ι ℂ H) (Δ : ι → ℝ) (hΔ : ∀ i, 0 ≤ Δ i)
    (φ : H) (hφ : φ ≠ 0) (s : ℝ) (hs : 0 ≤ s)
    (hE : Summable (fun i => Δ i * ‖⟪b i, φ⟫_ℂ‖ ^ 2)) :
    ‖φ‖ ^ 2 * Real.exp (-(2 * s * ((∑' i, Δ i * ‖⟪b i, φ⟫_ℂ‖ ^ 2) / ‖φ‖ ^ 2)))
      ≤ ∑' i, Real.exp (-(2 * s * Δ i)) * ‖⟪b i, φ⟫_ℂ‖ ^ 2
```
(Proof of Jensen: `exp x ≥ 1 + x` applied to `x = -2s(Δ_i - m)`, summed against the weights.)

### M03 `ImpurityBound/Hilbert/MobiusCovariance.lean` — Eq. (S2)

Paper Sec. S3 last paragraph: `⟨D⟩_{U†ψ_u} = λ⟨D⟩_{ψ_u}`, `λ = (1+|z₀|²)/(1-|z₀|²)`.

1. `adjoint_action_L0`: for `z₀ : ℂ`, `‖z₀‖ < 1`, `g = !![1, z₀; conj z₀, 1]`,
   `g * !![1/2,0;0,-1/2] * g⁻¹ = λ • !![1/2,0;0,-1/2] + (-z₀/(1-‖z₀‖²)) • !![0,1;0,0] + (conj z₀/(1-‖z₀‖²)) • !![0,0;1,0]`
   with `λ = (1+‖z₀‖²)/(1-‖z₀‖²)`.  Also record that `g` acts on the unit disk as
   `m(z) = (z+z₀)/(1+conj z₀ * z)` and that `!![e^{t/2},0;0,e^{-t/2}]` acts as the dilation
   `z ↦ e^t z` (so `diag(1/2,-1/2)` is the generator represented by `L₀`).
2. `expectation_eq_zero_of_weight`: in a complex inner-product space `V` (the dense domain),
   `J A : V →ₗ[ℂ] V`, `J` symmetric (`⟪J x, y⟫ = ⟪x, J y⟫`), `J ∘ A - A ∘ J = κ • A`, `κ ≠ 0`,
   `J ψ = 0` ⟹ `⟪ψ, A ψ⟫_ℂ = 0`.
3. `mobius_expectation`: operators `L0 L1 Lm1 Lb0 Lb1 Lbm1 : V →ₗ[ℂ] V` with `L0`, `Lb0` symmetric,
   `[L0,L1] = -L1`, `[L0,Lm1] = Lm1`, same for the barred ones, `L0` commuting with `Lb1,Lbm1`
   and `Lb0` with `L1,Lm1`; a unitary `U : V ≃ₗᵢ[ℂ] V` with
   `U ((L0+Lb0) (U.symm x)) = lam • (L0+Lb0) x + α • L1 x + β • Lm1 x + α' • Lb1 x + β' • Lbm1 x`
   (`lam : ℝ`), and `ψ` with `L0 ψ = Lb0 ψ` (rotation invariance).  Then
   `⟪U.symm ψ, (L0+Lb0) (U.symm ψ)⟫_ℂ = lam * ⟪ψ, (L0+Lb0) ψ⟫_ℂ`.

### M04 `ImpurityBound/Analysis/DiscreteLaplace.lean` — partition sums `∑ wₙ e^{-βEₙ}`

Used for the open channel (`Z(L,β) = Tr e^{-βH}`) and the closed channel (`‖e^{-πuD}B‖²`).
Setting: `{κ : Type*} (w E : κ → ℝ)`, `hw : ∀ n, 0 ≤ w n`,
`hS : ∀ β > 0, Summable (fun n => w n * Real.exp (-(β * E n)))`.

```lean
namespace ImpurityBound
noncomputable def laplaceSum (w E : κ → ℝ) (β : ℝ) : ℝ := ∑' n, w n * Real.exp (-(β * E n))
noncomputable def laplaceMoment (w E : κ → ℝ) (k : ℕ) (β : ℝ) : ℝ := ∑' n, w n * E n ^ k * Real.exp (-(β * E n))

theorem summable_laplaceMoment (hw hS) (k : ℕ) {β} (hβ : 0 < β) :
    Summable (fun n => w n * |E n| ^ k * Real.exp (-(β * E n)))
theorem laplaceSum_pos (hw hS) (hne : ∃ n, 0 < w n) {β} (hβ : 0 < β) : 0 < laplaceSum w E β
theorem hasDerivAt_laplaceMoment (hw hS) (k) {β} (hβ : 0 < β) :
    HasDerivAt (laplaceMoment w E k) (-(laplaceMoment w E (k+1) β)) β      -- k = 0 gives Z' = -∑ wEe^{-βE}
theorem contDiffOn_laplaceSum (hw hS) : ContDiffOn ℝ ∞ (laplaceSum w E) (Set.Ioi 0)
theorem convexOn_log_laplaceSum (hw hS hne) : ConvexOn ℝ (Set.Ioi 0) (fun β => Real.log (laplaceSum w E β))
theorem contDiffOn_log_laplaceSum (hw hS hne) : ContDiffOn ℝ ∞ (fun β => Real.log (laplaceSum w E β)) (Set.Ioi 0)
theorem deriv_log_laplaceSum (hw hS hne) (hβ : 0 < β) :
    deriv (fun β => Real.log (laplaceSum w E β)) β = -(laplaceMoment w E 1 β / laplaceSum w E β)

/-- vacuum + gap: tail estimate behind Eq. (19). -/
theorem laplaceSum_gap_tail (hw hS) (vac : κ) (hvac : E vac = 0) {gap : ℝ} (hgap : ∀ n, n ≠ vac → gap ≤ E n)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    0 ≤ laplaceSum w E t - w vac ∧
    laplaceSum w E t - w vac ≤ (laplaceSum w E t₀ - w vac) * Real.exp (-((t - t₀) * gap))
/-- trivially: `w vac ≤ laplaceSum w E t` when `E vac = 0`. -/

-- unweighted case `w = 1` (honest trace):  Gibbs entropy
noncomputable def gibbsEntropy (E : κ → ℝ) (β : ℝ) : ℝ :=
  Real.log (laplaceSum 1 E β) + β * laplaceMoment 1 E 1 β / laplaceSum 1 E β
theorem gibbsEntropy_nonneg [Nonempty κ] (hS) (hβ : 0 < β) : 0 ≤ gibbsEntropy E β      -- = -∑ pₙ log pₙ
theorem gibbsEntropy_eq (…) : gibbsEntropy E β = Real.log (laplaceSum 1 E β) - β * deriv (fun b => Real.log (laplaceSum 1 E b)) β
/-- Free energy `F(T) = -T log Z(1/T)` is nonincreasing in `T` (nonnegative Gibbs entropy). -/
theorem freeEnergy_antitoneOn [Nonempty κ] (hS) :
    AntitoneOn (fun T => -T * Real.log (laplaceSum 1 E (1/T))) (Set.Ioi 0)
/-- and `deriv F T = - gibbsEntropy E (1/T)`. -/

/-- Third-derivative (third cumulant) bound used in Sec. S5:
`⟨e^{δ|E|}⟩ ≤ (Z(β-δ)+Z(β+δ))/Z(β)`, `|x|³ ≤ 6 e^{|x|}`, `|κ₃| ≤ 8⟨|E|³⟩`. -/
theorem abs_iteratedDeriv_three_log_laplaceSum_le (hw hS hne) {β δ : ℝ} (hδ : 0 < δ) (hβ : δ < β) :
    |iteratedDeriv 3 (fun b => Real.log (laplaceSum w E b)) β|
      ≤ 48 / δ ^ 3 * (laplaceSum w E (β - δ) + laplaceSum w E (β + δ)) / laplaceSum w E β
```
Hints: prove termwise differentiation with `hasDerivAt_tsum_of_isPreconnected` /
`hasDerivAt_tsum` on a neighbourhood `(β/2, ∞)`, dominating
`|E|^k e^{-βE} ≤ C_k (e^{-(β/2)E} + e^{-(3β/2)E})`.  `log Z` convex: Cauchy–Schwarz /
Hölder (`Real.inner_le_Lp_mul_Lq_tsum_of_nonneg`) or second derivative `= variance ≥ 0`.

### M05 `ImpurityBound/Analysis/CenteredDifference.lean` — displayed inequality of Sec. S5

```lean
/-- `|v''(w)| ≤ (4/h²) sup_{|t-w|≤h} |v| + (h/3) sup_{|t-w|≤h} |v'''|`. -/
theorem centered_difference_bound {v : ℝ → ℝ} {w h A B : ℝ} (hh : 0 < h)
    (hv : ContDiffOn ℝ 3 v (Set.Icc (w - h) (w + h)))     -- or: C³ on an open set containing the interval
    (hA : ∀ t ∈ Set.Icc (w - h) (w + h), |v t| ≤ A)
    (hB : ∀ t ∈ Set.Ioo (w - h) (w + h), |iteratedDeriv 3 v t| ≤ B) :
    |iteratedDeriv 2 v w| ≤ 4 * A / h ^ 2 + h * B / 3
```
A version with `ContDiffOn ℝ 3 v U`, `U` open, `Icc (w-h) (w+h) ⊆ U` is preferable for use
(derivatives are then honest `iteratedDeriv`).  Also provide the first-order analogue
`|v'(w)| ≤ A / h + h * B₂ / 2` (with `|v''| ≤ B₂`), used to pass uniform limits through
derivatives in M15.

### M06 `ImpurityBound/Analysis/DirichletTestFunctions.lean` — Eq. (11) ⟹ pressure bound

> **Coordination note (M06).** A dedicated agent may already be working on (or have finished)
> this module.  If the module file already exists when you start: do NOT edit it while the marker
> file `/tmp/claude-0/-home-user-impurity-bound/aa0bad83-ae52-554e-b9cb-18577b6722a0/scratchpad/M06/DONE`
> is absent — poll for the marker every 60 s (up to 90 min).  Once the marker exists, treat the
> file as finished work: verify it (compile, `#print axioms`, compare with this section), repair
> only genuine defects, and report.  If you are the agent that creates the file, create the
> marker (`touch …/M06/DONE`) at the very end, after `lake build` succeeds.

Paper: Eq. (11) and the two sentences after it; Sec. S2 second paragraph.

```lean
/-- Smooth compactly supported approximants of the first Dirichlet eigenfunction. -/
theorem exists_testFunction (ℓ : ℝ) (hℓ : 0 < ℓ) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∃ a b, 0 < a ∧ a < b ∧ b < ℓ ∧ tsupport φ ⊆ Set.Icc a b) ∧
      ∫ x, φ x ^ 2 = 1 ∧ ∫ x, deriv φ x ^ 2 ≤ Real.pi ^ 2 / ℓ ^ 2 + ε

/-- If a constant `τ` (a chiral stress-tensor expectation value) satisfies the quantum energy
inequality (11) for all smooth test functions supported in a segment of length `< 2L`, then
`τ ≥ -(c/(12π)) (π/(2L))² = -πc/(48L²)`. -/
theorem qei_lower_bound {τ c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L)
    (hqei : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ a b, b - a < 2 * L ∧ tsupport φ ⊆ Set.Icc a b) →
      -(c / (12 * Real.pi)) * ∫ x, deriv φ x ^ 2 ≤ τ * ∫ x, φ x ^ 2) :
    -(Real.pi * c / (48 * L ^ 2)) ≤ τ
```
Hint: `φ_δ(x) = sin(πx/ℓ) χ((x-δ)/δ) χ((ℓ-δ-x)/δ)` with `χ = Real.smoothTransition`; the
cut-off region contributes `O(δ)` to the Dirichlet energy because `|sin(πx/ℓ)| ≤ πx/ℓ = O(δ)`
there while `|χ'| ≤ M/δ`.  Normalize at the end.

### M07 `ImpurityBound/Analysis/LogConvex.lean` — second line of Eq. (3), Eqs. (2), (13), cross ratios

> **Coordination note (M07).** A dedicated agent may already be working on (or have finished)
> this module.  If the module file already exists when you start: do NOT edit it while the marker
> file `/tmp/claude-0/-home-user-impurity-bound/aa0bad83-ae52-554e-b9cb-18577b6722a0/scratchpad/M07/DONE`
> is absent — poll for the marker every 60 s (up to 90 min).  Once the marker exists, treat the
> file as finished work: verify it (compile, `#print axioms`, compare with this section), repair
> only genuine defects, and report.  If you are the agent that creates the file, create the
> marker (`touch …/M07/DONE`) at the very end, after `lake build` succeeds.

```lean
/-- A (generalised) power series with nonnegative coefficients is log-convex in `log x`. -/
theorem convexOn_log_tsum_exp {σ : Type*} (a h : σ → ℝ) (ha : ∀ k, 0 ≤ a k) (S : Set ℝ) (hS : Convex ℝ S)
    (hsum : ∀ t ∈ S, Summable (fun k => a k * Real.exp (h k * t)))
    (hpos : ∀ t ∈ S, 0 < ∑' k, a k * Real.exp (h k * t)) :
    ConvexOn ℝ S (fun t => Real.log (∑' k, a k * Real.exp (h k * t)))

/-- Crossing + convexity ⟹ tangent bound at `x = 1/2` (no differentiability needed). -/
theorem tangent_bound_of_crossing (I : ℝ → ℝ) (c : ℝ)
    (hconv : ConvexOn ℝ (Set.Iio 0) (fun t => I (Real.exp t)))
    (hcross : ∀ x, 0 < x → x < 1 → I x - I (1 - x) = 2 * c / 9 * Real.log (x / (1 - x)))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    I (1/2) + 2 * c / 9 * Real.log (2 * x) ≤ I x

/-- Packaged: `e^{2 I(x)} = ∑ a_k x^{h_k}`, `a_k ≥ 0`, plus crossing ⟹ the tangent bound. -/
theorem mutualInfo_tangent_bound {σ : Type*} (I : ℝ → ℝ) (c : ℝ) (a h : σ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hexp : ∀ x, 0 < x → x < 1 → HasSum (fun k => a k * x ^ h k) (Real.exp (2 * I x)))
    (hcross : …) {x} (hx0 : 0 < x) (hx1 : x < 1) : I (1/2) + 2 * c / 9 * Real.log (2 * x) ≤ I x

/-- "Differentiating at x = 1/2 gives ∂_{log x} I⁽³⁾ = 2c/9". -/
theorem deriv_log_at_half (I c) (hcross …) (hd : DifferentiableAt ℝ I (1/2)) : (1/2) * deriv I (1/2) = 2 * c / 9
```
Also in this file (small lemmas):
* `renyiEntropy n t = (1/(1-n)) * log t`, and Eq. (13): with `I = S₁ + S₂ - S₁₂` at `n = 3`,
  `t₁₂/(t₁ t₂) = exp (2 I)` for positive traces `t₁ t₂ t₁₂`.
* `crossRatio x₁ x₂ x₃ x₄ = (x₂-x₁)(x₄-x₃)/((x₃-x₁)(x₄-x₂))`; two unit intervals separated by
  `√2 - 1` have cross ratio `1/2`; the Sec. S3 configuration: the limit `x₁ → -∞` of the cross
  ratio of `(x₁, 0, 1/√2, √2)` is `1/2`, i.e. `(√2 - 1/√2)/√2 = 1/2`; reflection in the circle
  `|w-√2| = 1` (`w ↦ √2 + 1/(conj w - √2)`) maps `0 ↦ 1/√2` (and `∞ ↦ √2`), and in the
  coordinate `ζ = w - √2` it is `ζ ↦ 1/conj ζ`; `0` is outside the disk `|w-√2| < 1`.

### M08 `ImpurityBound/Geometry/Caps.lean` — Sec. S4, first paragraph

`namespace ImpurityBound.Geometry`
```lean
theorem tan_pi_div_eight : Real.tan (π / 8) = √2 - 1
theorem tan_three_arctan {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / √3) :
    Real.tan (3 * Real.arctan b) = 3 * b + 8 * b ^ 3 / (1 - 3 * b ^ 2)
theorem cayley_cube (t : ℂ) (h1 : 1 + t ≠ 0) (h3 : 1 + t ^ 3 ≠ 0) :
    (1 - t ^ 3) / (1 + t ^ 3) = (fun y : ℂ => y * (3 + y ^ 2) / (1 + 3 * y ^ 2)) ((1 - t) / (1 + t))
theorem cayley_cube_split (y : ℂ) (hy : 1 + 3 * y ^ 2 ≠ 0) :
    y * (3 + y ^ 2) / (1 + 3 * y ^ 2) = 3 * y - 8 * y ^ 3 / (1 + 3 * y ^ 2)
theorem norm_cayley_cube_le {y : ℂ} {b : ℝ} (hy : ‖y‖ ≤ b) (hb : b < 1 / √3) :
    ‖y * (3 + y ^ 2) / (1 + 3 * y ^ 2)‖ ≤ 3 * b + 8 * b ^ 3 / (1 - 3 * b ^ 2)
theorem disk_sqrt_two_iff (w : ℂ) (hw : 1 + w ≠ 0) :
    ‖w - (√2 : ℝ)‖ < 1 ↔ ‖(1 - w) / (1 + w)‖ < √2 - 1
/-- The disk `|y| < tan(π/24)` lies in the cap `|t³ - √2| < 1`, `t = (1-y)/(1+y)`. -/
theorem cap_contains_disk {y : ℂ} (hy : ‖y‖ < Real.tan (π / 24)) :
    ‖((1 - y) / (1 + y)) ^ 3 - (√2 : ℝ)‖ < 1
/-- Image of `|y| < b` in the `t`-plane: centre `(1+b²)/(1-b²)`, radius `2b/(1-b²)`. -/
theorem cayley_disk_image {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (y : ℂ) (hy : 1 + y ≠ 0) :
    ‖y‖ < b ↔ ‖(1 - y) / (1 + y) - (((1 + b ^ 2) / (1 - b ^ 2) : ℝ) : ℂ)‖ < 2 * b / (1 - b ^ 2)
/-- common radius after rescaling the centres to the cube roots of unity -/
noncomputable def sStar : ℝ := 2 * Real.tan (π / 24) / (1 + Real.tan (π / 24) ^ 2)
theorem sStar_eq_ratio : sStar = (2 * b / (1 - b ^ 2)) / ((1 + b ^ 2) / (1 - b ^ 2))  -- b = tan(π/24)
theorem sStar_eq_sin : sStar = Real.sin (π / 12)
theorem sStar_sq : sStar ^ 2 = (2 - √3) / 4
theorem sStar_pos, sStar_lt : sStar < √3 / 2      -- the three disks are disjoint
/-- rotation by 2π/3 preserves the cap condition: `((ω t)³ = t³)`; the three round disks
`|t - ω^k| < sStar` (after rescaling by the centre) lie in the three caps. -/
theorem three_round_disks_in_caps (k : Fin 3) {t : ℂ} (ht : ‖t - ω ^ (k:ℕ)‖ < sStar) :
    ‖(c₀ * t) ^ 3 - (√2 : ℝ)‖ < 1      -- c₀ = (1+b²)/(1-b²), ω = exp(2πi/3)
```

### M09 `ImpurityBound/Geometry/Constants.lean` — Sec. S4 numerics, Eqs. (S3), (S4)

`namespace ImpurityBound.Geometry` (does NOT import M08; `Cinv` is defined directly)
```lean
noncomputable def Cinv : ℝ := 11 + 6 * √3
theorem Cinv_eq_sin : 3 / (2 * Real.sin (π / 12) ^ 2) - 1 = Cinv
noncomputable def aStar : ℝ := (Cinv + √((Cinv + 1) * (Cinv - 1 / 2)))⁻¹
noncomputable def dStar : ℝ := aStar * √((Cinv + 1) / 2)
theorem aStar_pos ; theorem aStar_lt_dStar ; theorem dStar_add_aStar_lt_one
theorem inversive_inner : (2 * dStar ^ 2 - aStar ^ 2) / aStar ^ 2 = Cinv
theorem inversive_outer : (1 - dStar ^ 2 + aStar ^ 2) / (2 * aStar) = Cinv
noncomputable def qStar : ℝ := Real.exp (π / 3)
theorem qStar_mul_lt_one : qStar * (dStar + aStar) < 1
noncomputable def coshEll : ℝ := (1 - qStar ^ 2 * dStar ^ 2 + qStar ^ 2 * aStar ^ 2) / (2 * qStar * aStar)
theorem coshEll_gt : 7.20 < coshEll ; theorem coshEll_lt : coshEll < 7.22
noncomputable def ellStar : ℝ := Real.arcosh coshEll
theorem cosh_ellStar : Real.cosh ellStar = coshEll
theorem ellStar_pos : 0 < ellStar ; theorem ellStar_lt : ellStar < 8 / 3
noncomputable def lamStar : ℝ :=
  (1 + qStar ^ 2 * dStar ^ 2 - qStar ^ 2 * aStar ^ 2) / (2 * qStar * aStar * Real.sinh ellStar)
theorem lamStar_mul_sinh : lamStar * Real.sinh ellStar = (1 + qStar ^ 2 * dStar ^ 2 - qStar ^ 2 * aStar ^ 2) / (2 * qStar * aStar)
theorem lamStar_sq : lamStar ^ 2 = 1 + (Cinv + 1) / (2 * Real.sinh ellStar ^ 2)
theorem one_le_lamStar : 1 ≤ lamStar ; theorem lamStar_lt : lamStar < 10 / 9
/-- Eq. (S4). -/
theorem coefficient_lt : 35 * π / 288 + 5 * lamStar * ellStar / 24 < 1295 / 1296
theorem coefficient_lt_one : 35 * π / 288 + 5 * lamStar * ellStar / 24 < 1
/-- pressure integrals used before (S4): -/
theorem integral_pressure_weight : ∫ v in (2/3 : ℝ)..1, (1 + 1 / (4 * v ^ 2)) = 11 / 24
```
Numerical hints: `Real.pi_gt_d6`, `Real.pi_lt_d6`, `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`,
`Real.exp_bound`, `Real.sqrt_lt_sqrt`, `Real.lt_sqrt`, `nlinarith`.  Approximate values:
`√3 ≈ 1.7320508`, `C ≈ 21.3923`, `a ≈ 0.0232441`, `d ≈ 0.0777764`, `q ≈ 2.849654`,
`cosh ℓ ≈ 7.2108`, `ℓ ≈ 2.6639 < 8/3`, `cosh(8/3) ≈ 7.2307`, `λ ≈ 1.104 < 10/9`.
The margin `cosh ℓ < 7.22 < cosh(8/3)` is tight: plan rational enclosures carefully.

### M10 `ImpurityBound/Geometry/Mobius.lean` — the geometry behind Eq. (S3) and `C`, `a`, `d`

`namespace ImpurityBound.Geometry` (generic in the parameters; does not import M08/M09)

(a) Disk automorphisms.  `diskAut z₀ z = (z + z₀)/(1 + conj z₀ * z)`.
```lean
theorem diskAut_image_disk {z₀ : ℂ} (hz : ‖z₀‖ < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (w : ℂ) :
    (∃ z, ‖z‖ < ρ ∧ diskAut z₀ z = w) ↔
      ‖w - z₀ * ((1 - ρ ^ 2) / (1 - ‖z₀‖ ^ 2 * ρ ^ 2) : ℝ)‖ < ρ * (1 - ‖z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2 * ρ ^ 2)
/-- Eq. (S3): an inner disk of centre modulus `Dc` and radius `A` (`Dc + A < 1`) is the image of
the centred disk of radius `e^{-ℓ}` under a disk automorphism with parameter `|z₀| = k`, where
`cosh ℓ = (1 - Dc² + A²)/(2A)` and `λ sinh ℓ = (1 + Dc² - A²)/(2A)`, `λ = (1+k²)/(1-k²)`. -/
theorem exists_diskAut_params {A Dc : ℝ} (hA : 0 < A) (hD : 0 ≤ Dc) (h : Dc + A < 1) :
    ∃ k ℓ : ℝ, 0 ≤ k ∧ k < 1 ∧ 0 < ℓ ∧
      k * (1 - Real.exp (-ℓ) ^ 2) / (1 - k ^ 2 * Real.exp (-ℓ) ^ 2) = Dc ∧
      Real.exp (-ℓ) * (1 - k ^ 2) / (1 - k ^ 2 * Real.exp (-ℓ) ^ 2) = A ∧
      Real.cosh ℓ = (1 - Dc ^ 2 + A ^ 2) / (2 * A) ∧
      (1 + k ^ 2) / (1 - k ^ 2) * Real.sinh ℓ = (1 + Dc ^ 2 - A ^ 2) / (2 * A)
```
(b) Inversive distance.  Define the inversive distance of two circles
`(|c₁ - c₂|² - r₁² - r₂²)/(2 r₁ r₂)` and prove its invariance under Möbius transformations
(e.g. via Hermitian 2×2 matrices `!![1, -c; -conj c, |c|² - r²]` and congruence by `M`).
Record the three evaluations used in the paper:
`3/(2s²) - 1` (two disks of radius `s` centred at distinct cube roots of unity),
`(2d² - a²)/a²` (radius `a`, centres `±d`), and `(1 - d² + a²)/(2a)` (unit circle seen from
inside vs. disk of radius `a` centred at distance `d`; note the sign/orientation convention).

(c) Normal form of the three-disk configuration (Sec. S4, third paragraph).  For
`0 < s < √3/2` let `C = 3/(2s²) - 1`, `a = (C + √((C+1)(C-1/2)))⁻¹`, `d = a √((C+1)/2)`,
`ω = exp(2πi/3)`.  Prove: there is a Möbius transformation `M` (explicitly
`M z = i μ (z + κ)/(z - κ)` with `κ = √(1-s²)`, `μ = (1+s-κ)/(1+s+κ)`, or a variant) such that
* `M` maps the circle `|z - 1| = s` onto the unit circle and the open disk `|z - 1| < s`
  (minus the pole `κ`) into `{|w| > 1}`;
* `‖z - ω‖ < s ↔ ‖M z - p‖ < a` and `‖z - ω²‖ < s ↔ ‖M z + p‖ < a` for a point `p` with `‖p‖ = d`
  (centres opposite, at distance `d` from zero, equal radii `a`);
* `M` intertwines complex conjugation `z ↦ conj z` with a reflection through a diameter that
  exchanges the two inner disks.
State these as theorem(s) `three_disks_normal_form`.  (The values `a`, `d` are forced by
invariance of the inversive distance; an explicit computation is also fine.)

### M11 `ImpurityBound/CompactBoson/Theta.lean` — Sec. S1, Eq. (5), Fig. 1 claims

`namespace ImpurityBound.CompactBoson`
```lean
/-- `vᵀ Q v` for `Q = (1/√3) !![2,-1;-1,2]`, `v = (m,n)`. -/
noncomputable def qform (v : ℤ × ℤ) : ℝ := 2 / √3 * ((v.1:ℝ)^2 - v.1 * v.2 + (v.2:ℝ)^2)
theorem qform_eq_matrix : qform v = (vᵀ Q v)        -- with Q as a real 2×2 matrix; det Q = 1;
theorem Q_inv : Q⁻¹ = (1/√3) • !![2,1;1,2]  and  Q⁻¹ = S * Q * S, S = !![1,0;0,-1]
noncomputable def theta (t : ℝ) : ℝ := ∑' v : ℤ × ℤ, Real.exp (-π * t * qform v)
theorem summable_theta (ht : 0 < t) : Summable (fun v : ℤ × ℤ => Real.exp (-π * t * qform v))
theorem one_le_theta (ht : 0 < t) : 1 ≤ theta t
/-- Poisson resummation. -/
theorem theta_inv (ht : 0 < t) : theta (1 / t) = t * theta t
theorem tendsto_theta_atTop : Tendsto theta atTop (𝓝 1)
theorem theta_sub_one_le : ∃ K, ∀ t ≥ 1, theta t - 1 ≤ K * Real.exp (-π * t)   -- exponentially fast

/-- Eq. (S1), taken as the definition of `I⁽³⁾(1/2)` for the compact boson at radius `R`. -/
noncomputable def I3 (R : ℝ) : ℝ := 2 / 9 * Real.log 2 + Real.log (R * theta (R ^ 2) / theta 1)
theorem exp_two_I3 (hR : 0 < R) :
    Real.exp (2 * I3 R) = 2 ^ ((4:ℝ)/9) * (theta (R^2) * theta (R^2)⁻¹… )   -- i.e. the factor ϑ(R²)ϑ(R⁻²)/ϑ(1)² of [10]
theorem I3_one : I3 1 = 2 / 9 * Real.log 2
theorem I3_inv (hR : 0 < R) : I3 (1 / R) = I3 R                               -- T-duality
theorem tendsto_I3_sub_log : Tendsto (fun R => I3 R - Real.log R) atTop (𝓝 (2/9 * Real.log 2 - Real.log (theta 1)))

/-- Eq. (5). -/
noncomputable def gN (R : ℝ) : ℝ := 2 ^ (-(1:ℝ)/4) * √R
noncomputable def gD (R : ℝ) : ℝ := 2 ^ (-(1:ℝ)/4) / √R
theorem gN_inv : gN (1/R) = gD R ; theorem log_gN_sub_log_gD : log (gN R) - log (gD R) = log R
theorem sD_eq : Real.log (gD R) = -(1/2) * Real.log R - (1/4) * Real.log 2
theorem tendsto_sD : Tendsto (fun R => Real.log (gD R)) atTop atBot          -- no bound from c alone
/-- "the coefficient of I⁽³⁾(1/2) in Eq. (3) must be at least 1/2" -/
theorem coefficient_ge_half {α K : ℝ} (h : ∀ R ≥ 1, -α * I3 R - K ≤ Real.log (gD R)) : 1/2 ≤ α
/-- "a bound of this form needs an additive correction of at least (log 2)/36 at c = 1" -/
theorem additive_correction {K : ℝ} (h : -I3 1 - K ≤ Real.log (gD 1)) : Real.log 2 / 36 ≤ K
/-- Consistency of Eq. (3) with the exact Dirichlet/Neumann entropies at `c = 1`. -/
theorem main_bound_holds_dirichlet (hR : 0 < R) : -I3 R - 1 ≤ Real.log (gD R)
theorem main_bound_holds_neumann (hR : 0 < R) : -I3 R - 1 ≤ Real.log (gN R)
/-- product-theory remark: `1/(2R²) ≤ (c-1)/12` for `c = 2`, `R ≥ √6`. -/
```
Hints for `theta_inv`: `m² - mn + n² = (m - n/2)² + (3/4) n²`; apply the one-dimensional
Poisson/Jacobi identity twice (`jacobiTheta₂_functional_equation`, or
`Real.tsum_exp_neg_mul_int_sq` plus a shifted version obtained from `jacobiTheta₂`); the
intermediate double sum has signs `(-1)^{kn}` and is absolutely summable.  Finally relabel
`k ↦ -k`.

### M12 `ImpurityBound/Combinatorics/SurfaceGroupCount.lean` — Sec. S6 counting

> **Coordination note (M12).** A dedicated agent may already be working on (or have finished)
> this module.  If the module file already exists when you start: do NOT edit it while the marker
> file `/tmp/claude-0/-home-user-impurity-bound/aa0bad83-ae52-554e-b9cb-18577b6722a0/scratchpad/M12/DONE`
> is absent — poll for the marker every 60 s (up to 90 min).  Once the marker exists, treat the
> file as finished work: verify it (compile, `#print axioms`, compare with this section), repair
> only genuine defects, and report.  If you are the agent that creates the file, create the
> marker (`touch …/M12/DONE`) at the very end, after `lake build` succeeds.

`namespace ImpurityBound.Combinatorics`
```lean
variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]
/-- torus: commuting pairs. -/
theorem card_commuting_pairs : Fintype.card {p : G × G // p.1 * p.2 = p.2 * p.1} = Fintype.card (ConjClasses G) * Fintype.card G
/-- genus two: `|G|³ ≤ #{(a,b,c,d) : [a,b][c,d] = 1} ≤ |G|³ · k(G)`. -/
theorem card_genus_two_lower : Fintype.card G ^ 3 ≤ Fintype.card {q : G × G × G × G // ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1}
theorem card_genus_two_upper : Fintype.card {q : G × G × G × G // ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1} ≤ Fintype.card G ^ 3 * Fintype.card (ConjClasses G)
/-- conjugacy classes of `S_N` ↔ partitions of `N`. -/
theorem card_conjClasses_perm (N : ℕ) : Fintype.card (ConjClasses (Equiv.Perm (Fin N))) = Fintype.card (Nat.Partition N)
theorem card_partition_le_two_pow (N : ℕ) : Fintype.card (Nat.Partition N) ≤ 2 ^ N
/-- surface group: `Hom(π₁(Σ_g), G) ≃ {(aᵢ,bᵢ) : ∏ [aᵢ,bᵢ] = 1}` for the standard presentation. -/
def surfaceGroup (g : ℕ) : Type := PresentedGroup {surface relator}
def homSurfaceEquiv (g : ℕ) : (surfaceGroup g →* G) ≃ {f : Fin g → G × G // (List.ofFn fun i => ⁅(f i).1, (f i).2⁆).prod = 1}
/-- Summary in the paper's normalisation (`N ≥ 0`):
`#Hom(π₁(T²), S_N)/N! = p(N)` and `N! ≤ #Hom(π₁(Σ₂), S_N)/(N!)² ≤ N!·p(N) ≤ N!·2^N`. -/
theorem torus_weight …  ; theorem genus_two_weight_bounds …
```
Proof of the genus-two bounds: `N(g) := #{(a,b) : ⁅a,b⁆ = g}`; `#Hom = ∑_g N(g) N(g⁻¹)`,
`N(g⁻¹) = N(g)`; lower bound by Cauchy–Schwarz (`∑ N(g) = |G|²`); upper bound from
`N(g) ≤ N(1) = |G| k(G)` (`N(g) = ∑_b [g b ∼ b] |C(b)|`).

### M13 `ImpurityBound/Orbifold/Singlet.lean` — Eq. (S8)

`namespace ImpurityBound.Orbifold`.  Weights `w : κ → ℝ` (`w j = e^{-βE_j} ≥ 0`), `Summable w`,
`Z₁ = ∑' j, w j > 0`, `Zk k = ∑' j, w j ^ k` (so `Z₂ = Z(2β)`).
```lean
/-- trace of the permutation `σ` on the `N`-fold tensor power of the diagonal operator `w`:
sum over index tuples fixed by `σ`. -/
noncomputable def permTrace (w : κ → ℝ) {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑' i : {i : Fin N → κ // ∀ k, i (σ k) = i k}, ∏ k, w (i.1 k)
/-- cycle factorisation `Tr(σ ρ^{⊗N}) = ∏_{cycles C} Tr ρ^{|C|}` (fixed points are 1-cycles). -/
theorem permTrace_eq_prod_cycles (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (σ) :
    permTrace w σ = (σ.cycleType.map (fun k => ∑' j, w j ^ k)).prod * (∑' j, w j) ^ (N - σ.cycleType.sum)   -- or an equivalent formulation
/-- projection onto permutation singlets -/
noncomputable def orbifoldSum (w) (N) : ℝ := (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), permTrace w σ
/-- Eq. (S8). -/
theorem singlet_bounds (hw hs) (hZ : 0 < ∑' j, w j) (N : ℕ) :
    1 ≤ N.factorial * orbifoldSum w N / (∑' j, w j) ^ N ∧
    N.factorial * orbifoldSum w N / (∑' j, w j) ^ N ≤ 1 + (N.factorial - 1) * ((∑' j, w j ^ 2) / (∑' j, w j) ^ 2)
/-- Burnside: for finite `κ`, `orbifoldSum` is the trace over the symmetric subspace, i.e. the
sum over multisets of size `N`. -/
theorem orbifoldSum_eq_sym [Fintype κ] [DecidableEq κ] : orbifoldSum w N = ∑ s : Sym κ N, (s.1.map w).prod
```
(Each non-identity `σ` has a cycle of length `k ≥ 2`, and `∑ w^k ≤ Z₁^{k-2} ∑ w²`, so its
normalized term is `≤ Z₂/Z₁²`.)

### M14 `ImpurityBound/Thermo/Abstract.lean` — Eqs. (9), (4), (18), Sec. S2 first paragraph

```lean
/-- Eq. (9).  `FB` boundary free energy, `FBB` half... the strip free energy at fixed `L`. -/
theorem tangent_bracket (FB FBB : ℝ → ℝ) (hconc : ConcaveOn ℝ (Set.Ioi 0) FB)
    (hanti : AntitoneOn FBB (Set.Ioi 0)) (hle : ∀ T, 0 < T → FBB T / 2 ≤ FB T)
    {T : ℝ} (hT : 0 < T) (hdiff : DifferentiableAt ℝ FB T) :
    ∃ eB, Tendsto FB (𝓝[>] 0) (𝓝 eB) ∧ FBB T / 2 ≤ eB ∧ eB ≤ FB T + T * (-deriv FB T)

/-- Residual entropy and Eq. (18). `sB = -FB'` is monotone and bounded below. -/
theorem residual_entropy (FB : ℝ → ℝ) (hconc : ConcaveOn ℝ (Set.Ioi 0) FB)
    (hdiff : ∀ T, 0 < T → DifferentiableAt ℝ FB T) (m : ℝ) (hlow : ∀ T, 0 < T → m ≤ -deriv FB T) :
    ∃ s0 eB, m ≤ s0 ∧ Tendsto (fun T => -deriv FB T) (𝓝[>] 0) (𝓝 s0) ∧
      (∀ T, 0 < T → s0 ≤ -deriv FB T) ∧ MonotoneOn (fun T => -deriv FB T) (Set.Ioi 0) ∧
      Tendsto FB (𝓝[>] 0) (𝓝 eB) ∧
      (∀ T, 0 < T → FB T = eB - ∫ t in (0:ℝ)..T, -deriv FB t) ∧
      (fun T => FB T - (eB - T * s0)) =o[𝓝[>] 0] (fun T => T)

/-- Eq. (4): the entropy lost on cooling equals `∫₀^{T₀} C_B/T dT`. -/
theorem entropy_loss_integral (sB : ℝ → ℝ) (s0 T0 : ℝ) (hT0 : 0 < T0)
    (hdiff : ∀ T, 0 < T → DifferentiableAt ℝ sB T) (hmono : MonotoneOn sB (Set.Ioi 0))
    (hlim : Tendsto sB (𝓝[>] 0) (𝓝 s0)) :
    IntervalIntegrable (fun T => (T * deriv sB T) / T) MeasureTheory.volume 0 T0 ∧
      ∫ T in (0:ℝ)..T0, (T * deriv sB T) / T = sB T0 - s0 ∧ 0 ≤ sB T0 - s0

/-- Sec. S2: Eq. (1) follows from Eq. (8).  `G L β = log Z(L,β)`, `J β = 2 log z_B(β)`. -/
theorem strip_entropy_limit (G : ℝ → ℝ → ℝ) (J : ℝ → ℝ) (c β₀ : ℝ) (hβ₀ : 0 < β₀)
    (hconv : ∀ L, 0 < L → ConvexOn ℝ (Set.Ioi 0) (G L))
    (hdiff : ∀ L, 0 < L → DifferentiableAt ℝ (G L) β₀) (hJ : DifferentiableAt ℝ J β₀)
    (K γ η L₀ : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (happrox : ∀ L, L₀ ≤ L → ∀ β, |β - β₀| < η → |G L β - Real.pi * c * L / (6 * β) - J β| ≤ K * Real.exp (-(γ * L))) :
    Tendsto (fun L => (G L β₀ - β₀ * deriv (G L) β₀) - Real.pi * c / 3 * L / β₀) atTop
      (𝓝 (J β₀ - β₀ * deriv J β₀))
```
(S2 proof: convexity brackets `deriv (G L) β₀` between backward/forward difference quotients
with step `ε = β₀ (β₀/L)²`.)

### M15 `ImpurityBound/Thermo/HeatCapacity.lean` — Sec. S5 (imports M04, M05)

```lean
/-- Sec. S5.  `J β = 2 log z_B(β)` (boundary energy normalised, `e_B = 0`), `E L` the spectrum of
the strip of width `L`.  Hypothesis `h19` is Eq. (19) in logarithmic form with the prefactor
bounded uniformly (Eq. (17)).  Conclusion: `J` is `C²` and `β² J''(β) → 0`, i.e. `C_B → 0`. -/
theorem heat_capacity_vanishes (κ : ℝ → Type*) (E : (L : ℝ) → κ L → ℝ) [∀ L, Nonempty (κ L)]
    (hS : ∀ L, 0 < L → ∀ β, 0 < β → Summable (fun n => Real.exp (-(β * E L n))))
    (J : ℝ → ℝ) (c K gap Jinf : ℝ) (hgap : 0 < gap)
    (h19 : ∀ L β, 0 < β → β ≤ L →
      0 ≤ Real.log (∑' n, Real.exp (-(β * E L n))) - Real.pi * c * L / (6 * β) - J β ∧
      Real.log (∑' n, Real.exp (-(β * E L n))) - Real.pi * c * L / (6 * β) - J β
        ≤ K * Real.exp (-(2 * Real.pi * (L / β - 1) * gap)))
    (hlim : Tendsto J atTop (𝓝 Jinf)) :
    ContDiffOn ℝ 2 J (Set.Ioi 0) ∧ Tendsto (fun β => β ^ 2 * iteratedDeriv 2 J β) atTop (𝓝 0)
```
Follow Sec. S5: `J_m(w) = log Z(mβ₀, β₀ w) - πcm/(6w)`; `|J_m - J(β₀·)| ≤ K' e^{-δm}` on
`[1/2,3/2]`; `|J_m'''| ≤ C m³` on `[3/4,5/4]` from M04's third-derivative bound with
`δ = β₀/m`; centered differences (M05) with `h = e^{-δm/3}` for `J_{m+1} - J_m` and for
`J_m - Jinf`; uniform limit of second derivatives; then `m → ∞`.

### M16 `ImpurityBound/Hilbert/HilbertSchmidt.lean` — Hilbert–Schmidt norm; Sec. S3 functional steps

* `trilinear_le_hilbertSchmidt`: Hilbert bases `b₁ b₂ b₃` of `H₁ H₂ H₃`, a bounded bilinear map
  `P : H₂ →L[ℂ] H₃ →L[ℂ] H₁` with `HasSum (fun (i,j,k) => ‖⟪b₁ i, P (b₂ j) (b₃ k)⟫_ℂ‖^2) S`.
  Then `‖⟪ψ, P v w⟫_ℂ‖ ≤ √S * ‖ψ‖ * ‖v‖ * ‖w‖`.  (So Eq. (14), a Hilbert–Schmidt bound, implies
  the trilinear bound used in `BulkCFT.P_bound`.)
* Sewing scalar (display in Sec. S3): trilinear forms `Wold Wnew : H → H → H → ℂ`, a unitary
  `V`, a vacuum `Ω` (`‖Ω‖ = 1`), a scalar `κ` with `Wnew (V v₁) v₂ v₃ = κ * Wold v₁ v₂ v₃`,
  `Wold Ω Ω Ω = 1`, `Wnew x Ω Ω = ⟪Ω, x⟫_ℂ` (the exterior of a round disk prepares the vacuum
  bra).  Then `κ = ⟪Ω, V Ω⟫_ℂ`, `‖κ‖ ≤ 1`, and the Hilbert–Schmidt sums satisfy
  `S_new = ‖κ‖² S_old` (unitary invariance of the HS norm in one leg), hence `S_new ≤ S_old`.
* Lower semicontinuity ("summing squared moduli first over any finite set of states proves
  `‖P‖_HS ≤ ‖W‖`"): if matrix elements `a n i → a∞ i` pointwise and
  `∑_{i∈s} ‖a n i‖² ≤ M` for all finite `s` and all `n`, then `Summable (‖a∞ i‖²)` and
  `∑' i, ‖a∞ i‖² ≤ M`.
* Contraction of legs (Sec. S4: `(s_*/s)^D`): if `‖⟪ψ, P v w⟫‖ ≤ N‖ψ‖‖v‖‖w‖` and `c₁ c₂ c₃` are
  contractions, then `P' v w := c₁† (P (c₂ v) (c₃ w))` obeys the same bound.

## 3. Wave-2 modules (assembly)

General rule for wave 2: the files `Core/Setup.lean`, `Core/VacuumAmplitude.lean`,
`Core/MainBound.lean`, `Core/LowTemperature.lean` (and `Orbifold/Main.lean`) already exist as
*skeletons*: all statements and docstrings are fixed by the orchestrator and every proof is
`sorry`.  The task is to replace every `sorry` by a proof **without changing any statement**
(adding auxiliary lemmas/definitions is fine).  If a statement is false or cannot be proved from
the available hypotheses, report exactly why (do not alter it silently).  Upstream skeleton
files may still contain `sorry` while you work (they are being filled in parallel); you may use
their statements freely.  `#print axioms` may therefore temporarily show `sorryAx` coming from
*other* files; your own file must contain no `sorry`.

### W1 `ImpurityBound/Core/VacuumAmplitude.lean` — Eqs. (6), (7), (12), (15)–(17)
Imports `Core/Setup`, M01, M02, M04, M06, M09.  Proof sketch:
* `Δ_nonneg` from `Δ_vac`, `gap_le`, `gap_pos`.  `inner_basis_ψt` from `ψt_semigroup`
  (for `u ≥ 1` propagate forward from `1`; for `u < 1` propagate from `u` to `1` and divide).
* `norm_sq_ψt`/`energy_ψt`: Parseval (`hasSum_norm_sq_inner`) and `inner_basis_ψt`.
* `Zstrip_pos` from `κ_nonempty`; `norm_ψt_pos` from `open_closed`.
* `rp_jensen`: M02 `reflection_positivity_bound` with `Ω`, `ψ = ψt β (2/3)`, `N = exp I3`,
  `A = expD (π/3) ∘L U ∘L expD ℓ` (so `A† ψt β (2/3) = expD ℓ (U.symm (ψt β 1))` by
  `ψt_semigroup` with `s = 1/3`), then M02 `jensen_spectral` for `φ = U.symm (ψt β 1)` and
  `F.mobius`.
* `zB_pos`: if `z_B = 0`, `rp_jensen` gives `0 < … ≤ 0`.
* `hasDerivAt_log_a0`, `meanD_eq_pressure`: M04 (`deriv_log_laplaceSum`) and `open_closed`.
* `pressure_ge`: `F.qei` and M06 `qei_lower_bound` for both chiral components.
* `log_a0_sub_le`: `v ↦ log a₀(v) - (πc/12)(v - 1/(4v))` is antitone on `[2/3, 1]`.
* `eq17`: `neg_log_a0_le`, `Geometry.coefficient_lt_one`, `c ≥ 0`.

### W2 `ImpurityBound/Core/MainBound.lean` — Eqs. (8)–(10), (3)
Imports W1, M14, M07.  `eq9`/`eq10` from M14 `tangent_bracket` with `FBB := F.FBB L`
(`FBB_antitoneOn` from M04 `freeEnergy_antitoneOn`, `half_FBB_le_FB` from `eq6` and
`inner_vac_ψt`).  `main_bound`: `eq10` at `L = 1/T` (`u = 1`) and `eq17`.
`TwistData.tangent_bound`: M07 `mutualInfo_tangent_bound`.

### W3 `ImpurityBound/Core/LowTemperature.lean` — Eqs. (1), (4), (18), (19), `C_B → 0`
Imports W2, M15 (and M14, M04).  `tendsto_sB`, `eq18*`: M14 `residual_entropy` with
`m = -I3 - c`.  `eq19`: M04 `laplaceSum_gap_tail` (`t₀ = 2π`, `t = 2πu`).  `eq1`: M14
`strip_entropy_limit` with `G L β = log Z(L,β)`, `J = 2 log z_B`, using `eq19_log` near `β₀`.
`contDiffOn_log_zB`/`tendsto_CB`: M15 `heat_capacity_vanishes` applied to the shifted spectrum
`E L n - 2 e_B` and `J β = 2 log z_B(β) + 2 β e_B` (so that `J → 2 s_B(0)` by `tendsto_log_zB`).
`eq4`: M14 `entropy_loss_integral`.

### W4 `ImpurityBound/Orbifold/Main.lean` — Eqs. (20)–(22), Sec. S6 (skeleton provided)
Imports M12, M13.

### W5 `ImpurityBound/Model/Trivial.lean` — consistency of the hypotheses
Construct explicit inhabitants, proving that the hypothesis structures are satisfiable:
```lean
namespace ImpurityBound.Model
/-- The trivial bulk theory: `c = 0`, `H = ℂ`, one state (the vacuum), `I⁽³⁾ = 0`,
`P v w = v * w`, `Θ = conj`, `U = 1`. -/
noncomputable def trivialBulk : BulkCFT
/-- A decoupled impurity with finitely many levels `ε : K → ℝ` at each end of the strip:
`ψt β u = ∑ₖ e^{-β εₖ}` (a positive number), strip spectrum `ε j + ε k` on `K × K`. -/
noncomputable def decoupledImpurity (K : Type) [Fintype K] [Nonempty K] (ε : K → ℝ) : BoundaryFlow trivialBulk
noncomputable def trivialTwist : TwistData trivialBulk          -- `I⁽³⁾(x) = 0`
theorem zB_decoupled (hβ : 0 < β) : (decoupledImpurity K ε).zB β = ∑ k, Real.exp (-(β * ε k))
/-- its boundary entropy is the Gibbs entropy of the impurity; the main bound reads `0 ≤ S`. -/
theorem sB_decoupled (hT : 0 < T) : (decoupledImpurity K ε).sB T = gibbsEntropy ε (1 / T)
/-- "even a decoupled impurity with a unique ground state can have arbitrarily many levels below
`T₀`": for `n` levels at energy `Δ > 0` above a unique ground state at `0`, the entropy
`log(1 + n e^{-Δ/T})` … tends to `log (n+1)` as `T → ∞` and to `0` as `T → 0`; hence the entropy
loss is unbounded in `n` at fixed bulk data. -/
theorem entropy_loss_unbounded : ∀ M : ℝ, ∃ (K) (ε) (T₀ : ℝ), 0 < T₀ ∧ M ≤ (decoupledImpurity K ε).sB T₀ - (decoupledImpurity K ε).s0
```
(`g_theorem` for the model: `T ↦ -T log ∑ e^{-ε/T}` is concave; use M04's convexity of `log Z`
and the perspective construction, or the second derivative.)

### W6 `ImpurityBound/Combinatorics/Mednykh.lean` — the character formula quoted in Sec. S6 (stretch)
The paper quotes `#Hom(π₁(Σ_g), S_N)/(N!)^g = (N!)^{g-1} ∑_R (dim R)^{2-2g}`.  Prove the
Frobenius–Mednykh formula for an arbitrary finite group `G`:
there are `n : ℕ` and `d : Fin n → ℕ` (`0 < d i`) with
`Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] (Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ))`
(Mathlib: Wedderburn–Artin over an algebraically closed field + Maschke), `n = k(G)`
(number of conjugacy classes), `∑ d i ^ 2 = |G|`, and for every `g ≥ 1`
`(#{(aᵢ,bᵢ)_{i<g} : ∏ ⁅aᵢ,bᵢ⁆ = 1} : ℂ) = |G|^{2g-1} ∑ i, (d i : ℂ)^{2-2g}` (integer powers, `zpow`).
Sketch: the regular trace gives `x(1) = |G|⁻¹ ∑ᵢ dᵢ tr(xᵢ)`; `K = ∑_{a,b} ⁅a,b⁆` is central and
acts on the block `i` as `(|G|/dᵢ)²`; the count is the coefficient of `1` in `K^g`.
Deduce the two special cases used in the paper (`g = 1`: `|G| k(G)`; `g = 2`:
`|G|³ ∑ dᵢ⁻²`, between `|G|³` and `|G|³ k(G)`), consistent with M12.

### W9 `ImpurityBound/Geometry/Assembly.lean` — tying Sec. S4 together
Imports M08, M09, M10.  Prove that the abstract constants of M09 are the geometric quantities
of M08/M10:
* `Cinv = 3/(2 sStar²) - 1` (from `sStar_eq_sin`, `Cinv_eq_sin`);
* M10(c) at `s = sStar`: the three round disks of radius `sStar` centred at the cube roots of
  unity are Möbius-equivalent to the unit circle (seen from inside) with two inner disks of
  radius `aStar` centred at opposite points at distance `dStar` from `0`;
* M10(a) with `A = qStar * aStar`, `Dc = qStar * dStar`: the inner disk rescaled by
  `q = e^{π/3}` is the image of the centred disk of radius `e^{-ellStar}` under a disk
  automorphism with `(1+|z₀|²)/(1-|z₀|²) = lamStar` (use `eq_ellStar_of_cosh`,
  `eq_lamStar_of_mul_sinh` from M09).
State a summary theorem `geometry_summary` bundling these facts.

### Root
`ImpurityBound.lean` imports everything; `scripts/AxiomAudit.lean` checks the axioms of every
declaration of the library.

## 4. Post-audit extensions

### X1 `ImpurityBound/Model/FreeBosonModular.lean` — an exact open/closed duality with `c = 1`
Imports Mathlib only.  `namespace ImpurityBound.Model.FreeBoson`.  Goal: a partition function that
is simultaneously a discrete open-channel sum and `e^{πcL/(6β)}` times a discrete closed-channel
sum with `c = 1` (the free boson `θ₃/η`), in real variables:
```lean
/-- Oscillator states: a countable type with a level, whose generating function is
`∑ q^{level} = ∏_{n ≥ 1} (1 - q^n)⁻¹` (e.g. `Σ n, Nat.Partition n`, or finitely supported
occupation numbers — your choice). -/
def Osc : Type
def Osc.level : Osc → ℕ
def Osc.vac : Osc
theorem Osc.level_eq_zero_iff (o : Osc) : o.level = 0 ↔ o = Osc.vac      -- unique vacuum
/-- States: a momentum `m : ℤ` and an oscillator state. -/
abbrev St : Type := ℤ × Osc
/-- Open-channel energies in units of `1/L`: `π (m²/2 + level - 1/24)`. -/
noncomputable def openEnergy (s : St) : ℝ := π * ((s.1 : ℝ) ^ 2 / 2 + s.2.level - 1 / 24)
/-- Closed-channel scaling dimensions `m² + 2 level`. -/
noncomputable def closedDim (s : St) : ℝ := (s.1 : ℝ) ^ 2 + 2 * s.2.level
theorem neg_pi_div_le_openEnergy (s : St) : -(π / 24) ≤ openEnergy s
theorem closedDim_nonneg (s : St) : 0 ≤ closedDim s
theorem closedDim_eq_zero_iff (s : St) : closedDim s = 0 ↔ s = (0, Osc.vac)
theorem one_le_closedDim (s : St) (hs : s ≠ (0, Osc.vac)) : 1 ≤ closedDim s
theorem summable_open {t : ℝ} (ht : 0 < t) : Summable (fun s : St => Real.exp (-(t * openEnergy s)))
theorem summable_closed {t : ℝ} (ht : 0 < t) : Summable (fun s : St => Real.exp (-(t * closedDim s)))
/-- Open/closed duality with `c = 1`:
`∑ₛ e^{-ε(s)/x} = e^{πx/6} ∑ₛ e^{-2πx Δ(s)}` for `x = L/β > 0`. -/
theorem open_closed_duality {x : ℝ} (hx : 0 < x) :
    ∑' s : St, Real.exp (-(openEnergy s / x))
      = Real.exp (π * x / 6) * ∑' s : St, Real.exp (-(2 * π * x * closedDim s))
```
Derivation: with `τ = i/(2x)` (`q = e^{2πiτ} = e^{-π/x}`), the left side is `θ₃(τ)/η(τ)`
(`θ₃(τ) = ∑ₘ e^{iπm²τ}`, `η(τ) = q^{1/24} ∏(1 - qⁿ)`), and
`θ₃(τ)/η(τ) = θ₃(-1/τ)/η(-1/τ)` by the two S-transformations (Mathlib: `jacobiTheta_S_smul` or
`Real.tsum_exp_neg_mul_int_sq`; `ModularForm.eta`, `eta_comp_eq_csqrt_I_inv` in
`Mathlib/NumberTheory/ModularForms/Discriminant.lean`).  The analytic generating function
`∑ₒ q^{level o} = ∏ₙ (1 - qⁿ)⁻¹` for `0 ≤ q < 1` must be proved (Mathlib has the formal power
series version `Nat.Partition.hasProd_genFun`; a direct proof via finite truncations and
monotone convergence is also fine).

### X2 `ImpurityBound/Model/FreeBosonHilbert.lean` — Hilbert-space constructions for the model
Imports Mathlib and `ImpurityBound.Hilbert.Diagonal`.  Generic in an index type `S` with a
distinguished vacuum `s₀ : S` and dimensions `d : S → ℝ` (`d s₀ = 0`).
* Index type `S × Bool` (each boundary-state label `s` gets a partner `(s, true)`), dimensions
  `dimPair (s, false) = d s`, `dimPair (s, true) = (2λ - 1) d s` for `s ≠ s₀` and `= 1` for
  `s = s₀` (`λ ≥ 1` a parameter).
* `H = lp (fun _ : S × Bool => ℂ) 2` with its standard Hilbert basis `stdBasis`.
* `conjOp : H →ₗᵢ⋆[ℂ] H`, pointwise complex conjugation: antilinear isometry, involutive, fixes
  every basis vector.
* `rot : H ≃ₗᵢ[ℂ] H`, the rotation by 45° in each plane spanned by `(s,false), (s,true)`,
  `s ≠ s₀`, and the identity on the `s₀` plane.  Properties: `rot` fixes the vacuum
  `stdBasis (s₀,false)`; `rot` and `rot.symm` commute with `conjOp`; and the *energy law*:
  for `x` with `x (s, true) = 0` for all `s` and finite energy,
  `HasSum (fun i => dimPair i * ‖⟪stdBasis i, rot.symm x⟫‖²) (λ * ∑' i, dimPair i * ‖⟪stdBasis i, x⟫‖²)`.
* A generic "amplitude" in any complex Hilbert space `H` with unit vector `Ω`, antilinear
  isometric involution `Θ` (`Θ Ω = Ω`) and bounded operator `A` (`A Ω = Ω`, `‖A x‖ ≤ ‖x‖`):
  `fakeP v w = ⟪Ω,v⟫ • A w + ⟪Ω,w⟫ • A v - (⟪Ω,v⟫ * ⟪Ω,w⟫) • Ω + (M * ⟪Θ v⊥, w⊥⟫) • Ω`,
  `v⊥ = v - ⟪Ω,v⟫ • Ω`, as a bilinear map `H →ₗ[ℂ] H →ₗ[ℂ] H`, with
  `fakeP_vac : fakeP Ω w = A w`;
  `fakeP_bound : ‖⟪φ, fakeP v w⟫‖ ≤ (3 + M) * ‖φ‖ * ‖v‖ * ‖w‖` (`0 ≤ M`);
  `fakeP_rp`: if `A` and its adjoint commute with `Θ`, `Θ ψ = ψ`, `⟪ψ, Ω⟫ = z > 0` and
  `‖A† ψ‖² ≤ M z²`, then `⟪ψ, fakeP (Θ v) v⟫` is a nonnegative real for every `v`.
  (Computation: with `a = ⟪Ω,v⟫`, the value is `|a|² z + 2 Re(conj a ⟪(A†ψ)⊥, v⊥⟫) + M z ‖v⊥‖²`.)

### X3 `ImpurityBound/Model/FreeBoson.lean` — a model of all hypotheses with `c = 1`
Imports X1, X2, `Core/LowTemperature`, `Analysis/DirichletTestFunctions`.  Construct
```lean
noncomputable def freeBosonBulk : BulkCFT          -- c = 1, ι = St × Bool, gap = 1
noncomputable def freeBosonFlow : BoundaryFlow freeBosonBulk
noncomputable def freeBosonTwist : TwistData freeBosonBulk
theorem freeBosonBulk_c : freeBosonBulk.c = 1
theorem exists_model_c_one : ∃ 𝒞 : BulkCFT, 𝒞.c = 1 ∧ Nonempty (BoundaryFlow 𝒞) ∧ Nonempty (TwistData 𝒞)
theorem meanD_freeBoson_pos : 0 < freeBosonFlow.meanD β u       -- the closed-channel state has excited components
```
Data: `Δ = dimPair` with `d = closedDim`, `λ = Geometry.lamStar`; `Θ = conjOp`; `U = rot`;
`A = expNegD (π/3) ∘ U ∘ expNegD ellStar`; `P = fakeP Ω Θ A M` with `M = ‖ψt (1/3)‖²`,
`I3 = log (3 + M)`; `ψt β u = ∑ₛ e^{-πu closedDim s} • stdBasis (s,false)` (independent of `β`: a
conformal boundary, `z_B = 1`); `κ L = St`, `E L s = openEnergy s / L`; `open_closed` from X1 at
`x = L/β`; `qei` with `τ₊ = τ₋ = p/2`, using `p = ⟨openEnergy⟩/L² ≥ -π/(24L²)` and M06's
`qei_of_lower_bound`; `rp` from `fakeP_rp` (`‖A†ψ_u‖ ≤ ‖ψ_{u+1/3}‖ ≤ ‖ψ_{1/3}‖`); `mobius` from the
energy law of `rot`; `g_theorem` trivial (`F_B = 0`); `TwistData` with
`I3fun x = I3 + (2/9) log (2x)` (a single positive power).  The module docstring must say
clearly that this is a *mathematical inhabitant* proving joint satisfiability of the hypotheses
with `c = 1` and a non-degenerate closed-channel state: the partition function is that of the
free boson, but `P`, `U`, `Θ` are constructed for the purpose and are not claimed to be the
sewing amplitude and Möbius unitary of the actual CFT.

### T1 `ImpurityBound/Core/Complements.lean` — complements found by the final audit
Imports `Core/LowTemperature`.  Port and polish the auditors' scratch proofs
(`…/scratchpad/audit-headline/Check3.lean`, `…/scratchpad/audit-trust/Probe2.lean`):
* `BoundaryFlow.rp_jensen_general`, `BoundaryFlow.eq16_general`: Eqs. (15)–(16) for every
  aspect ratio `u > 0` (the development had only `u = 2/3`), and the resulting uniform bound
  "at any fixed `u` … this already excludes an infinite entropy loss":
  `sB_ge_of_aspect_ratio : -I3 - c * K(u) ≤ s_B(T)` with an explicit `K(u)`.
* `BoundaryFlow.sB_eq_of_zB_shift`: "a constant shift of the boundary energy drops out of `s_B`";
  `BoundaryFlow.conformal_boundary_bound_shift`: `z_B(β) = g e^{-βe}` ⟹ `g ≥ exp(-I3 - c)`.
* `BoundaryFlow.ψt_eq_vac_of_c_eq_zero`: for `c = 0` the hypotheses force
  `ψt β u = z_B(β) • Ω` (so a `c = 0` model is necessarily degenerate).

### T2 `ImpurityBound/Model/AddImpurity.lean` — adding a decoupled impurity to any flow
Imports `Core/LowTemperature`, `Model/Trivial` (for the Gibbs-entropy lemmas).  Port
`…/scratchpad/audit-trust/AddImpurity.lean`: for any bulk `𝒞`, any `F : BoundaryFlow 𝒞` and a
finite level set `ε : K → ℝ`, `addImpurity F K ε : BoundaryFlow 𝒞` (`ψt ↦ Z_imp(β) • ψt`,
`E ↦ E + ε_j + ε_k`), with `zB_addImpurity`, `sB_addImpurity :
(addImpurity F K ε).sB T = F.sB T + gibbsEntropy ε (1/T)`, the corresponding statement for
`s0`, and the paper's sentence in full generality:
`entropy_loss_unbounded_of_flow (F : BoundaryFlow 𝒞) : ∀ M, ∃ F' : BoundaryFlow 𝒞, ∃ T₀ > 0, M ≤ F'.sB T₀ - F'.s0`
("The loss can be arbitrarily large in the same bulk theory").

### Post-audit fixes F1–F3 (confirmed findings of the final audit)

* **F1 `Orbifold/Link.lean`** — the lower bound of Eq. (22) is now derived as in the paper:
  `BoundaryFlow.tendsto_log_Zstrip`, `Orbifold.zB_orbifold`, `sB_orbifold`,
  `s0_of_singlet_projection`, `sUV_of_singlet_projection`, `eq22_of_singlet_projection`, from the
  Ref. [15] input `hZ` (the orbifold strip trace is the singlet projection `orbifoldSum` of `N`
  single-copy strips) and the Ref. [1] input `F1.s0 = -½ log 2`.  The older
  `s0_of_uniform_field` / `eq22_of_flows` assume `s_B = N s_h - ½ log N!` (`hsB`) and are kept as
  conditional helper forms.
* **F2 `Core/Discussion.lean`** — the Discussion section (`folded_wire_bound`,
  `tendsto_I3fun_atTop_of_tendsto_s0_atBot`), `tendsto_a0_atTop`, `twistFieldDim_three`,
  `product_theory_bound`, and `exists_residual_entropy_of_aspect_ratio` (finite residual entropy
  from any fixed aspect ratio, independent of the Sec. S4 numerics).
* **F3 `Geometry/Caps.lean`** — the reflection `t ↦ conj t` preserves `cap 0` and exchanges
  `cap 1`, `cap 2` (`cap_conj`, `cap_conj_zero`, `cap_conj_one`, `cap_conj_two`); docstring
  corrections in `Hilbert/MobiusCovariance.lean` and `Hilbert/HilbertSchmidt.lean`.

Verification procedure after the audit: `lake build`; `lake env lean scripts/AxiomAudit.lean`
(axioms of every declaration + import coverage of every file under `ImpurityBound/`);
`./scripts/kernel-replay.sh` (independent kernel replay with `leanchecker`, one module per
invocation).

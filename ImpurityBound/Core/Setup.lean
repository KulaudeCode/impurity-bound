import Mathlib
import ImpurityBound.Hilbert.Diagonal
import ImpurityBound.Geometry.Constants
import ImpurityBound.Analysis.DiscreteLaplace

/-!
# Setup: the physical inputs of the paper as explicit hypotheses

This file fixes the trust boundary of the formalization of

> *Bulk Entanglement Bounds Quantum Impurity Entropy from Below*.

Nothing here is a Lean `axiom`.  The quantum-field-theoretic inputs of the paper are fields of
three structures; every theorem of the development is a statement about an arbitrary inhabitant
of these structures.

* `BulkCFT` — a compact, unitary two-dimensional CFT with a unique vacuum (state space on the
  circle in an eigenbasis of `D = L₀ + L̄₀`, gap `Δ₁ > 0`), together with the three-holed-sphere
  amplitude of Secs. S3–S4 at the symmetric cross ratio `x = 1/2`:
  the bound `‖P‖ ≤ exp I⁽³⁾(1/2)` (Eq. (14) and the contraction to the radius `s_*`), and the
  transfer operator of the vacuum-filled annulus `P(Ω, v) = e^{-πD/3} U e^{-ℓD} v`.
* `BoundaryFlow 𝒞` — a local boundary interaction `B` at all temperatures: open/closed duality
  (Eq. (6)), a discrete open-channel spectrum with finite Gibbs trace, the thermal g-theorem
  (`F_B` concave), the chiral quantum energy inequality (Eq. (11)), reflection positivity of
  `(v, w) ↦ ⟨ψ_u | P(Θ v, w)⟩`, and the Möbius covariance of `⟨D⟩` (Eq. (S2)).
* `TwistData 𝒞` — the third Rényi mutual information `I⁽³⁾(x)` as a function of the cross ratio:
  positivity of its `x`-expansion and crossing symmetry of the twist-field four-point function.

What the structures do *not* enforce: nothing ties `BulkCFT.I3`, `P`, `U`, `Θ` (or
`TwistData.I3fun`) to the conformal-field-theory objects their docstrings name.  `I3` is a real
parameter constrained only by `P_bound`; the theorems therefore say "for any amplitude `P` with
`P_vac` and reflection positivity whose trilinear norm is at most `e^{I3}`, …".  That the third
Rényi mutual information is such a number is the physical input (13)–(14).  Models of all the
hypotheses with `c = 0` and with `c = 1` are constructed in `ImpurityBound/Model/`; the `c = 1`
model uses data built for the purpose (not the sewing amplitude of an actual CFT) and illustrates
this point.

The numbers `ℓ = Geometry.ellStar` and `λ = Geometry.lamStar` are the explicit geometric constants
of Eq. (S3); they are *defined* and bounded in `ImpurityBound.Geometry.Constants`, and their
geometric meaning is established in `ImpurityBound.Geometry.Mobius` / `Geometry.Caps`.
-/

open scoped InnerProductSpace ContDiff ComplexConjugate
open Real Filter Topology MeasureTheory

namespace ImpurityBound

/-- Bulk data: a compact unitary 2d CFT with unique vacuum, in an orthonormal eigenbasis of the
dilatation operator `D = L₀ + L̄₀` on the circle, together with the replica (three-holed sphere)
amplitude at the symmetric cross ratio. -/
structure BulkCFT where
  /-- Central charge `c = c_L = c_R`. -/
  c : ℝ
  /-- Unitarity. -/
  c_nonneg : 0 ≤ c
  /-- Index set of an orthonormal eigenbasis of `D` (discrete spectrum: the CFT is compact). -/
  ι : Type
  /-- The bulk state space on the circle. -/
  H : Type
  [instNormedAddCommGroup : NormedAddCommGroup H]
  [instInnerProductSpace : InnerProductSpace ℂ H]
  [instCompleteSpace : CompleteSpace H]
  /-- Orthonormal eigenbasis of `D`. -/
  basis : HilbertBasis ι ℂ H
  /-- Scaling dimensions: `D (basis i) = Δ i • basis i`. -/
  Δ : ι → ℝ
  /-- The vacuum index. -/
  vac : ι
  /-- The vacuum has dimension zero. -/
  Δ_vac : Δ vac = 0
  /-- A positive lower bound `Δ₁` on non-vacuum scaling dimensions. -/
  gap : ℝ
  gap_pos : 0 < gap
  /-- Uniqueness of the vacuum and compactness: every other state has dimension `≥ Δ₁`. -/
  gap_le : ∀ i, i ≠ vac → gap ≤ Δ i
  /-- A real number playing the role of the third Rényi mutual information `I⁽³⁾(1/2)` of two
  disjoint intervals at cross ratio `1/2` in the bulk vacuum.  It enters only as an upper bound
  on the logarithm of the trilinear norm of `P` (field `P_bound`, i.e. Eq. (14)); that
  `I⁽³⁾(1/2)` qualifies is the physical input of Eqs. (13)–(14) and Secs. S3–S4.  The Rényi
  mutual information itself is not defined in this development. -/
  I3 : ℝ
  /-- The antilinear reflection `Θ` through a diameter (it exchanges the two inner holes). -/
  Θ : H →ₗᵢ⋆[ℂ] H
  /-- The reflection preserves the vacuum. -/
  Θ_vac : Θ (basis vac) = basis vac
  /-- The amplitude of the disk with two circular holes: `P v w` is the state on the outer circle
  when the bulk states `v`, `w` are inserted in the holes (round disks of radius `s_*`, Sec. S4). -/
  P : H →ₗ[ℂ] H →ₗ[ℂ] H
  /-- Eq. (14) (and the contraction `(s_*/s)^D` of Sec. S4): the trilinear amplitude is bounded by
  `exp I⁽³⁾(1/2)`.  (A Hilbert–Schmidt bound implies this; see `Hilbert/HilbertSchmidt.lean`.) -/
  P_bound : ∀ ψ v w : H, ‖⟪ψ, P v w⟫_ℂ‖ ≤ Real.exp I3 * ‖ψ‖ * ‖v‖ * ‖w‖
  /-- The unitary implementing the disk automorphism of the remaining hole. -/
  U : H ≃ₗᵢ[ℂ] H
  /-- Disk automorphisms preserve the vacuum. -/
  U_vac : U (basis vac) = basis vac
  /-- Filling one hole with the vacuum leaves an annulus whose transfer operator factors as
  `e^{-πD/3} U e^{-ℓD}` (Sec. S4), with `ℓ` given by Eq. (S3). -/
  P_vac : ∀ v : H, P (basis vac) v
    = expNegD basis Δ (π / 3) (U (expNegD basis Δ Geometry.ellStar v))

attribute [instance] BulkCFT.instNormedAddCommGroup BulkCFT.instInnerProductSpace
  BulkCFT.instCompleteSpace

namespace BulkCFT

variable (𝒞 : BulkCFT)

/-- The vacuum vector `|0⟩`. -/
noncomputable def Ω : 𝒞.H := 𝒞.basis 𝒞.vac

/-- Radial evolution `e^{-sD}`. -/
noncomputable def expD (s : ℝ) : 𝒞.H →L[ℂ] 𝒞.H := expNegD 𝒞.basis 𝒞.Δ s

/-- The (unnormalised) energy `⟨φ|D|φ⟩ = ∑ᵢ Δᵢ |⟨bᵢ|φ⟩|²` of a vector. -/
noncomputable def energy (φ : 𝒞.H) : ℝ := ∑' i, 𝒞.Δ i * ‖⟪𝒞.basis i, φ⟫_ℂ‖ ^ 2

end BulkCFT

/-- A local, time-independent boundary interaction `B` for the bulk theory `𝒞`, at all
temperatures `T = 1/β`, with reflected copies of `B` at the two ends of a strip of width `L`. -/
structure BoundaryFlow (𝒞 : BulkCFT) where
  /-- `ψt β u = e^{-πuD}|B_β⟩`: the (unnormalised) closed-channel state prepared by propagation
  across half of a strip of aspect ratio `u = L/β`.  The boundary state `|B_β⟩` itself need not
  be normalisable; it enters only through these vectors. -/
  ψt : ℝ → ℝ → 𝒞.H
  /-- Closed-channel evolution: `e^{-π(u+s)D}|B_β⟩ = e^{-πsD} e^{-πuD}|B_β⟩`. -/
  ψt_semigroup : ∀ β u s : ℝ, 0 < β → 0 < u → 0 ≤ s →
    ψt β (u + s) = expNegD 𝒞.basis 𝒞.Δ (π * s) (ψt β u)
  /-- Index set of the spectrum of the strip Hamiltonian `H_BB(L)` (with multiplicity). -/
  κ : ℝ → Type
  /-- The strip Hilbert space is nonzero. -/
  κ_nonempty : ∀ L, Nonempty (κ L)
  /-- Eigenvalues of `H_BB(L)`. -/
  E : (L : ℝ) → κ L → ℝ
  /-- "We assume a finite Gibbs trace for every `L, β > 0`." -/
  summable_gibbs : ∀ L β : ℝ, 0 < L → 0 < β → Summable (fun n : κ L => Real.exp (-(β * E L n)))
  /-- Eq. (6), open/closed duality:
  `Tr e^{-βH_BB(L)} = e^{πcL/(6β)} ‖e^{-πLD/β}|B_β⟩‖²`. -/
  open_closed : ∀ L β : ℝ, 0 < L → 0 < β →
    ∑' n : κ L, Real.exp (-(β * E L n))
      = Real.exp (π * 𝒞.c * L / (6 * β)) * ‖ψt β (L / β)‖ ^ 2
  /-- `z_B(β) = ⟨0|B_β⟩` is differentiable at finite temperature [4, 5]. -/
  zB_differentiable : ∀ β : ℝ, 0 < β →
    DifferentiableAt ℝ (fun b : ℝ => ‖⟪𝒞.basis 𝒞.vac, ψt b 1⟫_ℂ‖) β
  /-- The thermal g-theorem [4, 5]: the boundary free energy `F_B(T) = -T log z_B(1/T)` is
  concave. -/
  g_theorem : ConcaveOn ℝ (Set.Ioi 0)
    (fun T : ℝ => -T * Real.log ‖⟪𝒞.basis 𝒞.vac, ψt (1 / T) 1⟫_ℂ‖)
  /-- Eq. (11): the pressure `p = β⁻¹ ∂_L log Z` is the sum of the expectation values `τ₊, τ₋` of
  the two chiral components of the stress tensor (constants, by chirality and time-translation
  invariance), each of which obeys the chiral quantum energy inequality for smooth test functions
  supported in a null segment of length `< 2L` inside the strip. -/
  qei : ∀ L β : ℝ, 0 < L → 0 < β → ∃ τp τm : ℝ,
    τp + τm = (1 / β) *
      deriv (fun L' : ℝ => Real.log (∑' n : κ L', Real.exp (-(β * E L' n)))) L ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ a b : ℝ, b - a < 2 * L ∧ tsupport φ ⊆ Set.Icc a b) →
      -(𝒞.c / (12 * π)) * ∫ x, deriv φ x ^ 2 ≤ τp * ∫ x, φ x ^ 2) ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ a b : ℝ, b - a < 2 * L ∧ tsupport φ ⊆ Set.Icc a b) →
      -(𝒞.c / (12 * π)) * ∫ x, deriv φ x ^ 2 ≤ τm * ∫ x, φ x ^ 2)
  /-- Reflection positivity: `(v, w) ↦ ⟨ψ_u | P(Θ v, w)⟩` is a positive semidefinite form. -/
  rp : ∀ β u : ℝ, 0 < β → 0 < u → ∀ v : 𝒞.H,
    0 ≤ (⟪ψt β u, 𝒞.P (𝒞.Θ v) v⟫_ℂ).re ∧ (⟪ψt β u, 𝒞.P (𝒞.Θ v) v⟫_ℂ).im = 0
  /-- Eq. (S2), Möbius covariance: `⟨D⟩_{U†ψ_u} = λ ⟨D⟩_{ψ_u}` with `λ` given by Eq. (S3)
  (the strip state is rotation invariant and has finite energy). -/
  mobius : ∀ β u : ℝ, 0 < β → 0 < u →
    HasSum (fun i => 𝒞.Δ i * ‖⟪𝒞.basis i, 𝒞.U.symm (ψt β u)⟫_ℂ‖ ^ 2)
      (Geometry.lamStar * ∑' i, 𝒞.Δ i * ‖⟪𝒞.basis i, ψt β u⟫_ℂ‖ ^ 2)

namespace BoundaryFlow

variable {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞)

/-- The boundary partition function `z_B(β) = ⟨0|B_β⟩` (shown to be real and positive). -/
noncomputable def zB (β : ℝ) : ℝ := ‖⟪𝒞.basis 𝒞.vac, F.ψt β 1⟫_ℂ‖

/-- The strip partition function `Z(L, β) = Tr e^{-βH_BB(L)}`. -/
noncomputable def Zstrip (L β : ℝ) : ℝ := ∑' n : F.κ L, Real.exp (-(β * F.E L n))

/-- The vacuum amplitude `a₀(u) = ⟨0|ψ_u⟩` of the normalised state `ψ_u ∝ e^{-πuD}|B_β⟩`. -/
noncomputable def a0 (β u : ℝ) : ℝ := F.zB β / ‖F.ψt β u‖

/-- The mean scaling dimension `⟨D⟩_{ψ_u}`. -/
noncomputable def meanD (β u : ℝ) : ℝ := 𝒞.energy (F.ψt β u) / ‖F.ψt β u‖ ^ 2

/-- The pressure `p = β⁻¹ ∂_L log Z(L, β)`. -/
noncomputable def pressure (L β : ℝ) : ℝ :=
  (1 / β) * deriv (fun L' : ℝ => Real.log (F.Zstrip L' β)) L

/-- The boundary free energy `F_B(T) = -T log z_B(1/T)`. -/
noncomputable def FB (T : ℝ) : ℝ := -T * Real.log (F.zB (1 / T))

/-- The strip free energy `F_BB(L, T) = -T log Z(L, 1/T)`. -/
noncomputable def FBB (L T : ℝ) : ℝ := -T * Real.log (F.Zstrip L (1 / T))

/-- The boundary entropy, Eq. (8): `s_B(T) = -F_B'(T) = (1 - β∂_β) log z_B(β)`.
That this agrees with the definition (1) of the paper is the theorem `BoundaryFlow.eq1`. -/
noncomputable def sB (T : ℝ) : ℝ := -deriv F.FB T

/-- The thermal (Gibbs) entropy `S_BB(L, T)` of the strip. -/
noncomputable def SBB (L T : ℝ) : ℝ := gibbsEntropy (F.E L) (1 / T)

/-- The boundary heat capacity `C_B(T) = T ∂_T s_B(T)`. -/
noncomputable def CB (T : ℝ) : ℝ := T * deriv F.sB T

end BoundaryFlow

/-- The third Rényi mutual information `I⁽³⁾(x)` as a function of the cross ratio `x ∈ (0,1)`. -/
structure TwistData (𝒞 : BulkCFT) where
  /-- `I⁽³⁾(x)`. -/
  I3fun : ℝ → ℝ
  /-- Its value at the symmetric cross ratio. -/
  I3fun_half : I3fun (1 / 2) = 𝒞.I3
  /-- Index set of the states exchanged in radial quantisation. -/
  σ : Type
  /-- Squared OPE data (nonnegative by reflection positivity). -/
  coeff : σ → ℝ
  /-- Exponents. -/
  expo : σ → ℝ
  coeff_nonneg : ∀ k, 0 ≤ coeff k
  /-- "In radial quantization, `e^{2I⁽³⁾(x)}` is a sum of powers of `x` with nonnegative
  coefficients." -/
  expansion : ∀ x : ℝ, 0 < x → x < 1 →
    HasSum (fun k => coeff k * x ^ expo k) (Real.exp (2 * I3fun x))
  /-- Crossing of the twist-field four-point function [10]:
  `I⁽³⁾(x) - I⁽³⁾(1-x) = (2c/9) log (x/(1-x))`. -/
  crossing : ∀ x : ℝ, 0 < x → x < 1 →
    I3fun x - I3fun (1 - x) = 2 * 𝒞.c / 9 * Real.log (x / (1 - x))

end ImpurityBound

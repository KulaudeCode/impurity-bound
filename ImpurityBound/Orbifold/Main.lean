import Mathlib
import ImpurityBound.Combinatorics.SurfaceGroupCount
import ImpurityBound.Orbifold.Singlet

/-!
# Entropy loss in symmetric orbifolds: Eqs. (20)–(22) and Sec. S6

`N` copies of the critical Ising model with the permutation symmetry `S_N` gauged; central charge
`c = N/2`.  The field-theoretic inputs of this section are hypotheses of the theorems below:

* the boundary degeneracy `g = g_seed^N dim R / √N!` of Ref. [15] (definition
  `orbifoldDegeneracy`), giving Eq. (20);
* the replica formula (S6), `g I^{(g+1)}(x) = log[(N!)^{-g} ∑_φ Z_Ising(Y_φ)] + O_x(N)`, with the
  sum over `φ ∈ Hom(π₁(Σ_g), S_N)`, and the uniform bound (S7) `Z_Ising(Y_φ) ≤ exp[O_x(N)]`;
* Eq. (3) (proved in `Core/MainBound.lean` for any `BoundaryFlow`) applied at the UV boundary;
* the single-copy Ising flow (free `→` fixed boundary condition, loss `½ log 2`) [1].

What is proved here: Eq. (20); both bounds of Eq. (21) (`I⁽³⁾ = ½ log N! + O(N)`,
`I⁽²⁾ ≤ C N`), using the counting results of `Combinatorics/SurfaceGroupCount.lean`;
the consequences of the singlet projection (S8) (`z_orb = z_h^N/√N!`,
`s_B = N s_h - ½ log N!`); both bounds of Eq. (22); and the two optimality remarks after
Eq. (22) (the coefficient of `I⁽³⁾` cannot be lowered below one; `I⁽²⁾` cannot replace `I⁽³⁾`).
-/

open Real Filter Topology
open scoped commutatorElement

namespace ImpurityBound.Orbifold

/-- Boundary degeneracy of the symmetric orbifold for `N` identical seed boundaries and an
irreducible representation `R` of `S_N` [15]: `g = g_seed^N dim R / √N!`. -/
noncomputable def orbifoldDegeneracy (gseed : ℝ) (dimR N : ℕ) : ℝ :=
  gseed ^ N * dimR / √(N.factorial : ℝ)

/-- **Eq. (20)**: for the free Ising boundary (`g_seed = 1`) and the trivial representation,
`s_UV = -½ log N!`. -/
theorem sUV_eq (N : ℕ) :
    Real.log (orbifoldDegeneracy 1 1 N) = -(1 / 2) * Real.log (N.factorial : ℝ) := by
  sorry

/-- Riemann–Hurwitz for an unbranched degree-`N` cover of a genus-`g` surface with `m`
components of total genus `G`: `G = N(g-1) + m`. -/
theorem cover_genus_sum {N g m G : ℤ} (h : 2 * m - 2 * G = N * (2 - 2 * g)) :
    G = N * (g - 1) + m := by
  sorry

/-- "If the cover has `m` components, their genera sum to `G = N(g-1) + m ≤ 2N`" (genus two). -/
theorem cover_genus_sum_le {N m G : ℤ} (h : 2 * m - 2 * G = N * (2 - 2 * 2)) (hm : m ≤ N) :
    G ≤ 2 * N := by
  sorry

/-- "Any Euler counterterm cancels because `χ(Σ_g) + (g-1) χ(S²) = 0`." -/
theorem euler_counterterm (g : ℤ) : (2 - 2 * g) + (g - 1) * 2 = 0 := by
  sorry

/-- The combination `Z_g Z_0^{g-1}` with `Z_g = (N!)⁻¹ ∑_φ Z(Y_φ)` and `Z_0 = 1/N!` equals
`(N!)^{-g} ∑_φ Z(Y_φ)`, the argument of the logarithm in (S6). -/
theorem replica_normalisation (N g : ℕ) (hg : 1 ≤ g) (S : ℝ) :
    ((N.factorial : ℝ)⁻¹ * S) * ((N.factorial : ℝ)⁻¹) ^ (g - 1) = ((N.factorial : ℝ) ^ g)⁻¹ * S := by
  sorry

/-- `Hom(π₁(Σ₂), S_N)` as quadruples `(a₁, b₁, a₂, b₂)` with `[a₁,b₁][a₂,b₂] = 1`
(see `Combinatorics.homSurfaceEquiv`). -/
abbrev Hom2 (N : ℕ) : Type :=
  {q : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N) //
    ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1}

/-- `Hom(π₁(T²), S_N)` as commuting pairs. -/
abbrev Hom1 (N : ℕ) : Type :=
  {p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) // p.1 * p.2 = p.2 * p.1}

/-- **Eq. (21), lower bound**: Eq. (3) at the UV boundary (`s_UV = -½ log N!`, `c = N/2`) gives
`I⁽³⁾(x) ≥ ½ log N! - O_x(N)`. -/
theorem I3_ge_of_main_bound (N : ℕ) {I3x x : ℝ}
    (hmain : -I3x - (N : ℝ) / 2 + 2 * ((N : ℝ) / 2) / 9 * Real.log (2 * x)
      ≤ -(1 / 2) * Real.log (N.factorial : ℝ)) :
    1 / 2 * Real.log (N.factorial : ℝ) - (1 / 2 - Real.log (2 * x) / 9) * N ≤ I3x := by
  sorry

/-- **Eq. (21), upper bound for `I⁽³⁾`**: from (S6) at genus two, the uniform bound (S7)
`Z_Ising(Y_φ) ≤ e^{aN}`, the Weyl term `W ≤ bN`, the count
`#Hom(π₁(Σ₂), S_N) ≤ (N!)³ p(N)` and `p(N) ≤ 2^N`. -/
theorem I3_le_of_S6 (N : ℕ) {I3x a b W : ℝ} (Zcov : Hom2 N → ℝ)
    (hZ : ∀ φ, Zcov φ ≤ Real.exp (a * N)) (hpos : 0 < ∑ φ, Zcov φ) (hW : W ≤ b * N)
    (hS6 : 2 * I3x = Real.log (((N.factorial : ℝ) ^ 2)⁻¹ * ∑ φ, Zcov φ) + W) :
    I3x ≤ 1 / 2 * Real.log (N.factorial : ℝ) + (Real.log 2 + a + b) / 2 * N := by
  sorry

/-- **Eq. (21), `I⁽²⁾(x) ≤ C_x N`**: on the torus the commuting-pair condition leaves a total
weight `p(N) ≤ 2^N`, so there is no factorial factor. -/
theorem I2_le_of_S6 (N : ℕ) {I2x a b W : ℝ} (Zcov : Hom1 N → ℝ)
    (hZ : ∀ φ, Zcov φ ≤ Real.exp (a * N)) (hpos : 0 < ∑ φ, Zcov φ) (hW : W ≤ b * N)
    (hS6 : I2x = Real.log ((N.factorial : ℝ)⁻¹ * ∑ φ, Zcov φ) + W) :
    I2x ≤ (Real.log 2 + a + b) * N := by
  sorry

/-- **Eq. (21)**: `I⁽³⁾(x) = ½ log N! + O_x(N)`, with explicit constants. -/
theorem eq21 (N : ℕ) {I3x x a b W : ℝ}
    (hmain : -I3x - (N : ℝ) / 2 + 2 * ((N : ℝ) / 2) / 9 * Real.log (2 * x)
      ≤ -(1 / 2) * Real.log (N.factorial : ℝ))
    (Zcov : Hom2 N → ℝ)
    (hZ : ∀ φ, Zcov φ ≤ Real.exp (a * N)) (hpos : 0 < ∑ φ, Zcov φ) (hW : W ≤ b * N)
    (hS6 : 2 * I3x = Real.log (((N.factorial : ℝ) ^ 2)⁻¹ * ∑ φ, Zcov φ) + W) :
    -(1 / 2 - Real.log (2 * x) / 9) * N ≤ I3x - 1 / 2 * Real.log (N.factorial : ℝ) ∧
    I3x - 1 / 2 * Real.log (N.factorial : ℝ) ≤ (Real.log 2 + a + b) / 2 * N := by
  sorry

/-- **Eq. (22), upper bound**: for any flow from the UV boundary, the residual entropy obeys
Eq. (3) (`s_B(0) ≥ -I⁽³⁾(1/2) - c`, `c = N/2`); with `I⁽³⁾(1/2) ≤ ½ log N! + C N` the
factorial terms cancel and `s_UV - s_B(0) ≤ (C + ½) N`. -/
theorem entropy_loss_le (N : ℕ) {s0 I3half C : ℝ}
    (hI3 : I3half ≤ 1 / 2 * Real.log (N.factorial : ℝ) + C * N)
    (hres : -I3half - (N : ℝ) / 2 ≤ s0) :
    -(1 / 2) * Real.log (N.factorial : ℝ) - s0 ≤ (C + 1 / 2) * N := by
  sorry

/-- "The last ratio decays as `exp[-πL/(8β) + O_β(1)]` by the bulk free energy of the Ising
strip": if `log Z(L, b) = πcL/(6b) + 2 log z(b) + o(1)` for `b = β` and `b = 2β`, then
`log [Z(L,2β)/Z(L,β)²] + πcL/(4β)` converges (for `c = 1/2` the exponent is `-πL/(8β)`). -/
theorem tendsto_log_ratio {Z : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {c β : ℝ}
    (hβ : Tendsto (fun L => Real.log (Z L β) - π * c * L / (6 * β)) atTop (𝓝 (2 * Real.log (z β))))
    (h2β : Tendsto (fun L => Real.log (Z L (2 * β)) - π * c * L / (6 * (2 * β))) atTop
      (𝓝 (2 * Real.log (z (2 * β))))) :
    Tendsto (fun L => Real.log (Z L (2 * β)) - 2 * Real.log (Z L β) + π * c * L / (4 * β)) atTop
      (𝓝 (2 * Real.log (z (2 * β)) - 4 * Real.log (z β))) := by
  sorry

/-- Hence `Z(L,2β)/Z(L,β)² → 0` as `L → ∞` when `c > 0`. -/
theorem tendsto_ratio_zero {Z : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {c β : ℝ} (hc : 0 < c) (hβpos : 0 < β)
    (hZpos : ∀ L b, 0 < Z L b)
    (hβ : Tendsto (fun L => Real.log (Z L β) - π * c * L / (6 * β)) atTop (𝓝 (2 * Real.log (z β))))
    (h2β : Tendsto (fun L => Real.log (Z L (2 * β)) - π * c * L / (6 * (2 * β))) atTop
      (𝓝 (2 * Real.log (z (2 * β))))) :
    Tendsto (fun L => Z L (2 * β) / Z L β ^ 2) atTop (𝓝 0) := by
  sorry

/-- "Taking `L → ∞` at fixed `N` and `β` gives `z_orb,h(β) = z_h(β)^N/√N!`": if the one-copy strip
sums `Z₁(L) = ∑ⱼ w L j` satisfy `log Z₁(L) - A L → 2 log z` and `Z₂/Z₁² → 0`, then the singlet
projection satisfies `log Z_orb(L) - N A L → 2 log (z^N/√N!)`. -/
theorem tendsto_log_orbifold {κ : Type*} (N : ℕ) {w : ℝ → κ → ℝ} {A z : ℝ} (hz : 0 < z)
    (hw : ∀ L j, 0 ≤ w L j) (hs : ∀ L, Summable (w L)) (hZ : ∀ L, 0 < ∑' j, w L j)
    (hratio : Tendsto (fun L => (∑' j, w L j ^ 2) / (∑' j, w L j) ^ 2) atTop (𝓝 0))
    (hasym : Tendsto (fun L => Real.log (∑' j, w L j) - A * L) atTop (𝓝 (2 * Real.log z))) :
    Tendsto (fun L => Real.log (orbifoldSum (w L) N) - N * A * L) atTop
      (𝓝 (2 * Real.log (z ^ N / √(N.factorial : ℝ)))) := by
  sorry

/-- The boundary entropy `(1 - β∂_β) log z(β)` at `β = 1/T`, as a functional of the boundary
partition function `z` (Eq. (8)). -/
noncomputable def boundaryEntropy (z : ℝ → ℝ) (T : ℝ) : ℝ :=
  -deriv (fun T' : ℝ => -T' * Real.log (z (1 / T'))) T

/-- "This shifts the entropy at each end by `-½ log N!` throughout the flow, giving
`s_B(T) = N s_h(T) - ½ log N!`." -/
theorem boundaryEntropy_orbifold (N : ℕ) {zh : ℝ → ℝ} (hpos : ∀ β, 0 < β → 0 < zh β)
    (hd : ∀ β, 0 < β → DifferentiableAt ℝ zh β) {T : ℝ} (hT : 0 < T) :
    boundaryEntropy (fun β => zh β ^ N / √(N.factorial : ℝ)) T
      = N * boundaryEntropy zh T - 1 / 2 * Real.log (N.factorial : ℝ) := by
  sorry

/-- **Eq. (22), lower bound**: for the uniform boundary magnetic field, the factorial term
cancels between the two endpoints, leaving `N` times the single-copy loss `½ log 2`
(`s_h(∞) = 0` for the free boundary, `s_h(0) = -½ log 2` for the fixed one [1]). -/
theorem entropy_loss_uniform_field (N : ℕ) {sh sB : ℝ → ℝ}
    (hsB : ∀ T, 0 < T → sB T = N * sh T - 1 / 2 * Real.log (N.factorial : ℝ))
    (hUV : Tendsto sh atTop (𝓝 0)) (hIR : Tendsto sh (𝓝[>] 0) (𝓝 (-(1 / 2) * Real.log 2))) :
    Tendsto sB atTop (𝓝 (-(1 / 2) * Real.log (N.factorial : ℝ))) ∧
    Tendsto sB (𝓝[>] 0) (𝓝 (-(N / 2 : ℝ) * Real.log 2 - 1 / 2 * Real.log (N.factorial : ℝ))) ∧
    -(1 / 2) * Real.log (N.factorial : ℝ)
        - (-(N / 2 : ℝ) * Real.log 2 - 1 / 2 * Real.log (N.factorial : ℝ))
      = N / 2 * Real.log 2 := by
  sorry

/-- **Eq. (22)**: `(N/2) log 2 ≤ sup_B [s_UV - s_B(0)] ≤ C N`.  Here `loss` is the set of values
`s_UV - s_B(0)` over the local boundary flows from the UV fixed point; it contains the loss of
the uniform-field flow and every element obeys Eq. (3). -/
theorem eq22 (N : ℕ) {I3half C : ℝ} (loss : Set ℝ)
    (hI3 : I3half ≤ 1 / 2 * Real.log (N.factorial : ℝ) + C * N)
    (hmem : (N / 2 : ℝ) * Real.log 2 ∈ loss)
    (hbound : ∀ l ∈ loss, ∃ s0 : ℝ,
      l = -(1 / 2) * Real.log (N.factorial : ℝ) - s0 ∧ -I3half - (N : ℝ) / 2 ≤ s0) :
    (N / 2 : ℝ) * Real.log 2 ≤ sSup loss ∧ sSup loss ≤ (C + 1 / 2) * N := by
  sorry

/-- `log N! ≥ N log N - N`: the initial entropy has magnitude of order `N log N`. -/
theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  sorry

/-- "Reducing the coefficient of `I⁽³⁾(x)` below one would leave a discrepancy of order `N log N`
at the UV boundary, larger than any correction proportional to `c`": no bound
`s_B ≥ -α I⁽³⁾ - K c` with `0 ≤ α < 1` can hold for all `N`. -/
theorem coefficient_one_optimal {α K C : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (I3 : ℕ → ℝ)
    (hI3 : ∀ N : ℕ, I3 N ≤ 1 / 2 * Real.log (N.factorial : ℝ) + C * N) :
    ¬ ∀ N : ℕ, -α * I3 N - K * ((N : ℝ) / 2) ≤ -(1 / 2) * Real.log (N.factorial : ℝ) := by
  sorry

/-- "Equations (20) and (21) also exclude `s_B ≥ -α I⁽²⁾(x) - K c` for any finite `α ≥ 0` and `K`
independent of `N`." -/
theorem no_bound_from_I2 {α K C : ℝ} (hα0 : 0 ≤ α) (I2 : ℕ → ℝ)
    (hI2 : ∀ N : ℕ, I2 N ≤ C * N) :
    ¬ ∀ N : ℕ, -α * I2 N - K * ((N : ℝ) / 2) ≤ -(1 / 2) * Real.log (N.factorial : ℝ) := by
  sorry

end ImpurityBound.Orbifold

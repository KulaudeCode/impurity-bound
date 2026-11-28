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
  unfold orbifoldDegeneracy
  have h : (0 : ℝ) ≤ (N.factorial : ℝ) := by positivity
  rw [one_pow, Nat.cast_one, one_mul, one_div, Real.log_inv, Real.log_sqrt h]
  ring

/-- Riemann–Hurwitz for an unbranched degree-`N` cover of a genus-`g` surface with `m`
components of total genus `G`: `G = N(g-1) + m`. -/
theorem cover_genus_sum {N g m G : ℤ} (h : 2 * m - 2 * G = N * (2 - 2 * g)) :
    G = N * (g - 1) + m := by
  have h2 : 2 * G = 2 * (N * (g - 1) + m) := by linarith
  linarith

/-- "If the cover has `m` components, their genera sum to `G = N(g-1) + m ≤ 2N`" (genus two). -/
theorem cover_genus_sum_le {N m G : ℤ} (h : 2 * m - 2 * G = N * (2 - 2 * 2)) (hm : m ≤ N) :
    G ≤ 2 * N := by
  have h2 : 2 * G = 2 * (N + m) := by linarith
  linarith

/-- "Any Euler counterterm cancels because `χ(Σ_g) + (g-1) χ(S²) = 0`." -/
theorem euler_counterterm (g : ℤ) : (2 - 2 * g) + (g - 1) * 2 = 0 := by
  ring

/-- The combination `Z_g Z_0^{g-1}` with `Z_g = (N!)⁻¹ ∑_φ Z(Y_φ)` and `Z_0 = 1/N!` equals
`(N!)^{-g} ∑_φ Z(Y_φ)`, the argument of the logarithm in (S6). -/
theorem replica_normalisation (N g : ℕ) (hg : 1 ≤ g) (S : ℝ) :
    ((N.factorial : ℝ)⁻¹ * S) * ((N.factorial : ℝ)⁻¹) ^ (g - 1) = ((N.factorial : ℝ) ^ g)⁻¹ * S := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ, mul_inv, inv_pow]
  ring

/-- `Hom(π₁(Σ₂), S_N)` as quadruples `(a₁, b₁, a₂, b₂)` with `[a₁,b₁][a₂,b₂] = 1`
(see `Combinatorics.homSurfaceEquiv`). -/
abbrev Hom2 (N : ℕ) : Type :=
  {q : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N) //
    ⁅q.1, q.2.1⁆ * ⁅q.2.2.1, q.2.2.2⁆ = 1}

/-- `Hom(π₁(T²), S_N)` as commuting pairs. -/
abbrev Hom1 (N : ℕ) : Type :=
  {p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) // p.1 * p.2 = p.2 * p.1}

/-- A finite sum of terms each bounded by `M` is at most `(number of terms) · M`. -/
theorem sum_le_card_mul {ι : Type*} [Fintype ι] (Z : ι → ℝ) {M : ℝ} (hZ : ∀ φ, Z φ ≤ M) :
    ∑ φ, Z φ ≤ Fintype.card ι * M := by
  calc ∑ φ, Z φ ≤ ∑ _φ : ι, M := Finset.sum_le_sum fun φ _ => hZ φ
    _ = Fintype.card ι * M := by simp

/-- Sec. S6 counting at genus two, in the form used below:
`#Hom(π₁(Σ₂), S_N) ≤ (N!)³ p(N) ≤ (N!)³ 2^N`. -/
theorem card_Hom2_le (N : ℕ) : (Fintype.card (Hom2 N) : ℝ) ≤ (N.factorial : ℝ) ^ 3 * 2 ^ N := by
  have h := Combinatorics.card_genus_two_upper (Equiv.Perm (Fin N))
  rw [Fintype.card_perm, Fintype.card_fin, Combinatorics.card_conjClasses_perm] at h
  have h2 := Combinatorics.card_partition_le_two_pow N
  have h3 : Fintype.card (Hom2 N) ≤ N.factorial ^ 3 * 2 ^ N := by
    calc Fintype.card (Hom2 N) ≤ N.factorial ^ 3 * Fintype.card (Nat.Partition N) := by
          convert h
      _ ≤ N.factorial ^ 3 * 2 ^ N := Nat.mul_le_mul_left _ h2
  exact_mod_cast h3

/-- Sec. S6 counting on the torus, in the form used below:
`#Hom(π₁(T²), S_N) = p(N) N! ≤ 2^N N!`. -/
theorem card_Hom1_le (N : ℕ) : (Fintype.card (Hom1 N) : ℝ) ≤ 2 ^ N * (N.factorial : ℝ) := by
  have h := Combinatorics.card_commuting_pairs (Equiv.Perm (Fin N))
  rw [Fintype.card_perm, Fintype.card_fin, Combinatorics.card_conjClasses_perm] at h
  have h2 := Combinatorics.card_partition_le_two_pow N
  have h3 : Fintype.card (Hom1 N) ≤ 2 ^ N * N.factorial := by
    calc Fintype.card (Hom1 N) = Fintype.card (Nat.Partition N) * N.factorial := by
          convert h
      _ ≤ 2 ^ N * N.factorial := Nat.mul_le_mul_right _ h2
  exact_mod_cast h3

/-- **Eq. (21), lower bound**: Eq. (3) at the UV boundary (`s_UV = -½ log N!`, `c = N/2`) gives
`I⁽³⁾(x) ≥ ½ log N! - O_x(N)`. -/
theorem I3_ge_of_main_bound (N : ℕ) {I3x x : ℝ}
    (hmain : -I3x - (N : ℝ) / 2 + 2 * ((N : ℝ) / 2) / 9 * Real.log (2 * x)
      ≤ -(1 / 2) * Real.log (N.factorial : ℝ)) :
    1 / 2 * Real.log (N.factorial : ℝ) - (1 / 2 - Real.log (2 * x) / 9) * N ≤ I3x := by
  linarith

/-- **Eq. (21), upper bound for `I⁽³⁾`**: from (S6) at genus two, the uniform bound (S7)
`Z_Ising(Y_φ) ≤ e^{aN}`, the Weyl term `W ≤ bN`, the count
`#Hom(π₁(Σ₂), S_N) ≤ (N!)³ p(N)` and `p(N) ≤ 2^N`. -/
theorem I3_le_of_S6 (N : ℕ) {I3x a b W : ℝ} (Zcov : Hom2 N → ℝ)
    (hZ : ∀ φ, Zcov φ ≤ Real.exp (a * N)) (hpos : 0 < ∑ φ, Zcov φ) (hW : W ≤ b * N)
    (hS6 : 2 * I3x = Real.log (((N.factorial : ℝ) ^ 2)⁻¹ * ∑ φ, Zcov φ) + W) :
    I3x ≤ 1 / 2 * Real.log (N.factorial : ℝ) + (Real.log 2 + a + b) / 2 * N := by
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  have hS : ∑ φ, Zcov φ ≤ (N.factorial : ℝ) ^ 3 * 2 ^ N * Real.exp (a * N) :=
    (sum_le_card_mul Zcov hZ).trans
      (mul_le_mul_of_nonneg_right (card_Hom2_le N) (Real.exp_pos _).le)
  have hle : ((N.factorial : ℝ) ^ 2)⁻¹ * ∑ φ, Zcov φ
      ≤ (N.factorial : ℝ) * 2 ^ N * Real.exp (a * N) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc ∑ φ, Zcov φ ≤ (N.factorial : ℝ) ^ 3 * 2 ^ N * Real.exp (a * N) := hS
      _ = (N.factorial : ℝ) ^ 2 * ((N.factorial : ℝ) * 2 ^ N * Real.exp (a * N)) := by ring
  have hlog : Real.log (((N.factorial : ℝ) ^ 2)⁻¹ * ∑ φ, Zcov φ)
      ≤ Real.log (N.factorial : ℝ) + N * Real.log 2 + a * N := by
    calc Real.log (((N.factorial : ℝ) ^ 2)⁻¹ * ∑ φ, Zcov φ)
        ≤ Real.log ((N.factorial : ℝ) * 2 ^ N * Real.exp (a * N)) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (N.factorial : ℝ) + N * Real.log 2 + a * N := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
  linarith

/-- **Eq. (21), `I⁽²⁾(x) ≤ C_x N`**: on the torus the commuting-pair condition leaves a total
weight `p(N) ≤ 2^N`, so there is no factorial factor. -/
theorem I2_le_of_S6 (N : ℕ) {I2x a b W : ℝ} (Zcov : Hom1 N → ℝ)
    (hZ : ∀ φ, Zcov φ ≤ Real.exp (a * N)) (hpos : 0 < ∑ φ, Zcov φ) (hW : W ≤ b * N)
    (hS6 : I2x = Real.log ((N.factorial : ℝ)⁻¹ * ∑ φ, Zcov φ) + W) :
    I2x ≤ (Real.log 2 + a + b) * N := by
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  have hS : ∑ φ, Zcov φ ≤ 2 ^ N * (N.factorial : ℝ) * Real.exp (a * N) :=
    (sum_le_card_mul Zcov hZ).trans
      (mul_le_mul_of_nonneg_right (card_Hom1_le N) (Real.exp_pos _).le)
  have hle : (N.factorial : ℝ)⁻¹ * ∑ φ, Zcov φ ≤ 2 ^ N * Real.exp (a * N) := by
    rw [inv_mul_le_iff₀ hfac]
    calc ∑ φ, Zcov φ ≤ 2 ^ N * (N.factorial : ℝ) * Real.exp (a * N) := hS
      _ = (N.factorial : ℝ) * (2 ^ N * Real.exp (a * N)) := by ring
  have hlog : Real.log ((N.factorial : ℝ)⁻¹ * ∑ φ, Zcov φ) ≤ N * Real.log 2 + a * N := by
    calc Real.log ((N.factorial : ℝ)⁻¹ * ∑ φ, Zcov φ)
        ≤ Real.log (2 ^ N * Real.exp (a * N)) := Real.log_le_log (by positivity) hle
      _ = N * Real.log 2 + a * N := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
  linarith

/-- **Eq. (21)**: `I⁽³⁾(x) = ½ log N! + O_x(N)`, with explicit constants. -/
theorem eq21 (N : ℕ) {I3x x a b W : ℝ}
    (hmain : -I3x - (N : ℝ) / 2 + 2 * ((N : ℝ) / 2) / 9 * Real.log (2 * x)
      ≤ -(1 / 2) * Real.log (N.factorial : ℝ))
    (Zcov : Hom2 N → ℝ)
    (hZ : ∀ φ, Zcov φ ≤ Real.exp (a * N)) (hpos : 0 < ∑ φ, Zcov φ) (hW : W ≤ b * N)
    (hS6 : 2 * I3x = Real.log (((N.factorial : ℝ) ^ 2)⁻¹ * ∑ φ, Zcov φ) + W) :
    -(1 / 2 - Real.log (2 * x) / 9) * N ≤ I3x - 1 / 2 * Real.log (N.factorial : ℝ) ∧
    I3x - 1 / 2 * Real.log (N.factorial : ℝ) ≤ (Real.log 2 + a + b) / 2 * N := by
  have h1 := I3_ge_of_main_bound N hmain
  have h2 := I3_le_of_S6 N Zcov hZ hpos hW hS6
  constructor <;> linarith

/-- **Eq. (22), upper bound**: for any flow from the UV boundary, the residual entropy obeys
Eq. (3) (`s_B(0) ≥ -I⁽³⁾(1/2) - c`, `c = N/2`); with `I⁽³⁾(1/2) ≤ ½ log N! + C N` the
factorial terms cancel and `s_UV - s_B(0) ≤ (C + ½) N`. -/
theorem entropy_loss_le (N : ℕ) {s0 I3half C : ℝ}
    (hI3 : I3half ≤ 1 / 2 * Real.log (N.factorial : ℝ) + C * N)
    (hres : -I3half - (N : ℝ) / 2 ≤ s0) :
    -(1 / 2) * Real.log (N.factorial : ℝ) - s0 ≤ (C + 1 / 2) * N := by
  linarith

/-- "The last ratio decays as `exp[-πL/(8β) + O_β(1)]` by the bulk free energy of the Ising
strip": if `log Z(L, b) = πcL/(6b) + 2 log z(b) + o(1)` for `b = β` and `b = 2β`, then
`log [Z(L,2β)/Z(L,β)²] + πcL/(4β)` converges (for `c = 1/2` the exponent is `-πL/(8β)`). -/
theorem tendsto_log_ratio {Z : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {c β : ℝ}
    (hβ : Tendsto (fun L => Real.log (Z L β) - π * c * L / (6 * β)) atTop (𝓝 (2 * Real.log (z β))))
    (h2β : Tendsto (fun L => Real.log (Z L (2 * β)) - π * c * L / (6 * (2 * β))) atTop
      (𝓝 (2 * Real.log (z (2 * β))))) :
    Tendsto (fun L => Real.log (Z L (2 * β)) - 2 * Real.log (Z L β) + π * c * L / (4 * β)) atTop
      (𝓝 (2 * Real.log (z (2 * β)) - 4 * Real.log (z β))) := by
  convert h2β.sub (hβ.const_mul 2) using 1
  · funext L
    ring
  · ring_nf

/-- Hence `Z(L,2β)/Z(L,β)² → 0` as `L → ∞` when `c > 0`. -/
theorem tendsto_ratio_zero {Z : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {c β : ℝ} (hc : 0 < c) (hβpos : 0 < β)
    (hZpos : ∀ L b, 0 < Z L b)
    (hβ : Tendsto (fun L => Real.log (Z L β) - π * c * L / (6 * β)) atTop (𝓝 (2 * Real.log (z β))))
    (h2β : Tendsto (fun L => Real.log (Z L (2 * β)) - π * c * L / (6 * (2 * β))) atTop
      (𝓝 (2 * Real.log (z (2 * β))))) :
    Tendsto (fun L => Z L (2 * β) / Z L β ^ 2) atTop (𝓝 0) := by
  have h := tendsto_log_ratio hβ h2β
  have hlin : Tendsto (fun L : ℝ => -(π * c * L / (4 * β))) atTop atBot := by
    have hk : 0 < π * c / (4 * β) := by positivity
    have h1 : Tendsto (fun L : ℝ => π * c / (4 * β) * L) atTop atTop :=
      tendsto_id.const_mul_atTop hk
    refine (tendsto_neg_atTop_atBot.comp h1).congr fun L => ?_
    simp only [Function.comp_apply]
    ring
  have hneg : Tendsto (fun L => Real.log (Z L (2 * β)) - 2 * Real.log (Z L β)) atTop atBot := by
    refine (h.add_atBot hlin).congr fun L => ?_
    ring
  refine (Real.tendsto_exp_atBot.comp hneg).congr fun L => ?_
  have h1 := hZpos L (2 * β)
  have h2 := hZpos L β
  have h3 : Real.log (Z L β ^ 2) = 2 * Real.log (Z L β) := by
    rw [Real.log_pow]
    norm_num
  simp only [Function.comp_apply]
  rw [← h3, ← Real.log_div h1.ne' (pow_pos h2 2).ne', Real.exp_log (by positivity)]

/-- "Taking `L → ∞` at fixed `N` and `β` gives `z_orb,h(β) = z_h(β)^N/√N!`": if the one-copy strip
sums `Z₁(L) = ∑ⱼ w L j` satisfy `log Z₁(L) - A L → 2 log z` and `Z₂/Z₁² → 0`, then the singlet
projection satisfies `log Z_orb(L) - N A L → 2 log (z^N/√N!)`. -/
theorem tendsto_log_orbifold {κ : Type*} (N : ℕ) {w : ℝ → κ → ℝ} {A z : ℝ} (hz : 0 < z)
    (hw : ∀ L j, 0 ≤ w L j) (hs : ∀ L, Summable (w L)) (hZ : ∀ L, 0 < ∑' j, w L j)
    (hratio : Tendsto (fun L => (∑' j, w L j ^ 2) / (∑' j, w L j) ^ 2) atTop (𝓝 0))
    (hasym : Tendsto (fun L => Real.log (∑' j, w L j) - A * L) atTop (𝓝 (2 * Real.log z))) :
    Tendsto (fun L => Real.log (orbifoldSum (w L) N) - N * A * L) atTop
      (𝓝 (2 * Real.log (z ^ N / √(N.factorial : ℝ)))) := by
  have h1 := tendsto_log_orbifoldSum hw hs hZ hratio N
  have h2 := ((hasym.const_mul (N : ℝ)).add h1).sub_const (Real.log (N.factorial : ℝ))
  convert h2 using 1
  · funext L
    ring
  · congr 1
    have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
    rw [Real.log_div (pow_pos hz N).ne' (Real.sqrt_pos.mpr hfac).ne', Real.log_pow,
      Real.log_sqrt hfac.le]
    ring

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
  have hTne : T ≠ 0 := hT.ne'
  have hTinv : (0 : ℝ) < 1 / T := by positivity
  have hinv : DifferentiableAt ℝ (fun T' : ℝ => 1 / T') T := by
    simpa only [one_div] using differentiableAt_inv hTne
  have hz : DifferentiableAt ℝ (fun T' : ℝ => zh (1 / T')) T :=
    (hd (1 / T) hTinv).comp T hinv
  have hlog : DifferentiableAt ℝ (fun T' : ℝ => Real.log (zh (1 / T'))) T :=
    hz.log (hpos _ hTinv).ne'
  have hneg : DifferentiableAt ℝ (fun T' : ℝ => -T') T := differentiableAt_id.neg
  have hF : DifferentiableAt ℝ (fun T' : ℝ => -T' * Real.log (zh (1 / T'))) T := hneg.mul hlog
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  have hev : (fun T' : ℝ => -T' * Real.log (zh (1 / T') ^ N / √(N.factorial : ℝ)))
      =ᶠ[𝓝 T] fun T' => (N : ℝ) * (-T' * Real.log (zh (1 / T')))
        + T' * (1 / 2 * Real.log (N.factorial : ℝ)) := by
    filter_upwards [lt_mem_nhds hT] with T' hT'
    have hzpos : 0 < zh (1 / T') := hpos (1 / T') (by positivity)
    rw [Real.log_div (pow_pos hzpos N).ne' (Real.sqrt_pos.mpr hfac).ne', Real.log_pow,
      Real.log_sqrt hfac.le]
    ring
  have h1 : HasDerivAt (fun T' : ℝ => (N : ℝ) * (-T' * Real.log (zh (1 / T')))
        + T' * (1 / 2 * Real.log (N.factorial : ℝ)))
      ((N : ℝ) * deriv (fun T' : ℝ => -T' * Real.log (zh (1 / T'))) T
        + 1 * (1 / 2 * Real.log (N.factorial : ℝ))) T :=
    (hF.hasDerivAt.const_mul (N : ℝ)).add ((hasDerivAt_id T).mul_const _)
  unfold boundaryEntropy
  beta_reduce
  rw [hev.deriv_eq, h1.deriv]
  ring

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
  refine ⟨?_, ?_, by ring⟩
  · have h : Tendsto (fun T => N * sh T - 1 / 2 * Real.log (N.factorial : ℝ)) atTop
        (𝓝 (N * 0 - 1 / 2 * Real.log (N.factorial : ℝ))) :=
      (hUV.const_mul (N : ℝ)).sub_const _
    have he : (N : ℝ) * 0 - 1 / 2 * Real.log (N.factorial : ℝ)
        = -(1 / 2) * Real.log (N.factorial : ℝ) := by ring
    rw [he] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT using (hsB T hT).symm
  · have h : Tendsto (fun T => N * sh T - 1 / 2 * Real.log (N.factorial : ℝ)) (𝓝[>] 0)
        (𝓝 (N * (-(1 / 2) * Real.log 2) - 1 / 2 * Real.log (N.factorial : ℝ))) :=
      (hIR.const_mul (N : ℝ)).sub_const _
    have he : (N : ℝ) * (-(1 / 2) * Real.log 2) - 1 / 2 * Real.log (N.factorial : ℝ)
        = -(N / 2 : ℝ) * Real.log 2 - 1 / 2 * Real.log (N.factorial : ℝ) := by ring
    rw [he] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT using (hsB T hT).symm

/-- **Eq. (22)**: `(N/2) log 2 ≤ sup_B [s_UV - s_B(0)] ≤ C N`.  Here `loss` is the set of values
`s_UV - s_B(0)` over the local boundary flows from the UV fixed point; it contains the loss of
the uniform-field flow and every element obeys Eq. (3). -/
theorem eq22 (N : ℕ) {I3half C : ℝ} (loss : Set ℝ)
    (hI3 : I3half ≤ 1 / 2 * Real.log (N.factorial : ℝ) + C * N)
    (hmem : (N / 2 : ℝ) * Real.log 2 ∈ loss)
    (hbound : ∀ l ∈ loss, ∃ s0 : ℝ,
      l = -(1 / 2) * Real.log (N.factorial : ℝ) - s0 ∧ -I3half - (N : ℝ) / 2 ≤ s0) :
    (N / 2 : ℝ) * Real.log 2 ≤ sSup loss ∧ sSup loss ≤ (C + 1 / 2) * N := by
  have hub : ∀ l ∈ loss, l ≤ (C + 1 / 2) * N := by
    intro l hl
    obtain ⟨s0, rfl, hs0⟩ := hbound l hl
    exact entropy_loss_le N hI3 hs0
  have hbdd : BddAbove loss := ⟨_, hub⟩
  exact ⟨le_csSup hbdd hmem, csSup_le ⟨_, hmem⟩ hub⟩

/-- `log N! ≥ N log N - N`: the initial entropy has magnitude of order `N log N`. -/
theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  have h := Real.pow_div_factorial_le_exp (x := (N : ℝ)) hN'.le N
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (pow_pos hN' N).ne' hfac.ne', Real.log_pow] at h2
  linarith

/-- "Reducing the coefficient of `I⁽³⁾(x)` below one would leave a discrepancy of order `N log N`
at the UV boundary, larger than any correction proportional to `c`": no bound
`s_B ≥ -α I⁽³⁾ - K c` with `0 ≤ α < 1` can hold for all `N`. -/
theorem coefficient_one_optimal {α K C : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (I3 : ℕ → ℝ)
    (hI3 : ∀ N : ℕ, I3 N ≤ 1 / 2 * Real.log (N.factorial : ℝ) + C * N) :
    ¬ ∀ N : ℕ, -α * I3 N - K * ((N : ℝ) / 2) ≤ -(1 / 2) * Real.log (N.factorial : ℝ) := by
  intro h
  have hα : 0 < 1 - α := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (1 + (2 * α * C + K) / (1 - α)))
  have hNpos : (0 : ℝ) < N := (Real.exp_pos _).trans hN
  have hlogN : 1 + (2 * α * C + K) / (1 - α) < Real.log N := by
    rw [Real.lt_log_iff_exp_lt hNpos]
    exact hN
  have h1 := h N
  have h3 := log_factorial_ge N
  have h4 : α * I3 N ≤ α * (1 / 2 * Real.log (N.factorial : ℝ) + C * N) :=
    mul_le_mul_of_nonneg_left (hI3 N) hα0
  have h5 : (1 - α) * Real.log (N.factorial : ℝ) ≤ (2 * α * C + K) * N := by linarith
  have h6 : (1 - α) * (N * Real.log N - N) ≤ (1 - α) * Real.log (N.factorial : ℝ) :=
    mul_le_mul_of_nonneg_left h3 hα.le
  have h7 : (1 - α) * (Real.log N - 1) ≤ 2 * α * C + K := by
    by_contra hc
    have := mul_lt_mul_of_pos_right (not_le.mp hc) hNpos
    linarith
  have h8 : Real.log N - 1 ≤ (2 * α * C + K) / (1 - α) := by
    rw [le_div_iff₀ hα]
    linarith
  linarith

/-- "Equations (20) and (21) also exclude `s_B ≥ -α I⁽²⁾(x) - K c` for any finite `α ≥ 0` and `K`
independent of `N`." -/
theorem no_bound_from_I2 {α K C : ℝ} (hα0 : 0 ≤ α) (I2 : ℕ → ℝ)
    (hI2 : ∀ N : ℕ, I2 N ≤ C * N) :
    ¬ ∀ N : ℕ, -α * I2 N - K * ((N : ℝ) / 2) ≤ -(1 / 2) * Real.log (N.factorial : ℝ) := by
  intro h
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (1 + (2 * α * C + K)))
  have hNpos : (0 : ℝ) < N := (Real.exp_pos _).trans hN
  have hlogN : 1 + (2 * α * C + K) < Real.log N := by
    rw [Real.lt_log_iff_exp_lt hNpos]
    exact hN
  have h1 := h N
  have h3 := log_factorial_ge N
  have h4 : α * I2 N ≤ α * (C * N) := mul_le_mul_of_nonneg_left (hI2 N) hα0
  have h5 : Real.log (N.factorial : ℝ) ≤ (2 * α * C + K) * N := by linarith
  have h7 : Real.log N - 1 ≤ 2 * α * C + K := by
    by_contra hc
    have := mul_lt_mul_of_pos_right (not_le.mp hc) hNpos
    linarith
  linarith

end ImpurityBound.Orbifold

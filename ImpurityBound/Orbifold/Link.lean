import Mathlib
import ImpurityBound.Core.LowTemperature
import ImpurityBound.Orbifold.Main

/-!
# Symmetric orbifolds: link to the main theorem, the singlet projection, complements to Sec. S6

`Orbifold/Main.lean` states Eqs. (21) and (22) with Eq. (3) entering as a numerical hypothesis.
Here the same statements are derived for an actual `BoundaryFlow` of a bulk theory with central
charge `c = N/2`, using `main_theorem` (Eq. (3)) and `BoundaryFlow.s0_ge`.

## Eqs. (21) and (22) from Eq. (3)

* `I3fun_ge_of_flow`, `I3fun_ge_of_conformal` — Eq. (21), lower bound ("Applying Eq. (3) at the UV
  boundary gives `I⁽³⁾(x) ≥ ½ log N! - O_x(N)`").
* `entropy_loss_le_of_flow` — Eq. (22), upper bound, for every boundary flow of the theory.

## The lower bound of Eq. (22): from the singlet projection (S8) to `s_B = N s_h - ½ log N!`

The paper (p. 4) obtains the lower bound of Eq. (22) from one explicit flow:

> To see how much entropy a single flow can release, apply the same nonzero boundary magnetic
> field `h` to every copy.  […]  The projection onto permutation singlets contributes a factor
> `1/N!` to the strip partition function in the limit `L → ∞` at fixed `N` (Sec. S6).  This shifts
> the entropy at each end by `-½ log(N!)` throughout the flow, giving
> `s_B(T) = N s_h(T) - ½ log(N!)`, where `s_h(T)` is the boundary entropy of one Ising copy.  The
> factorial term cancels between the two endpoints, leaving `N` times the single-copy loss of
> `½ log 2`.

and (Sec. S6, last paragraph, after Eq. (S8)):

> The last ratio decays as `exp[-πL/(8β) + O_β(1)]` by the bulk free energy of the Ising strip.
> Taking `L → ∞` at fixed `N` and `β` gives `z_orb,h(β) = z_h(β)^N/√N!`.  Equation (8) then gives
> `s_B(T) = N s_h(T) - ½ log(N!)`.  The single-copy loss `½ log 2` [1] then gives the lower bound
> in Eq. (22).

The last section of this file formalizes this derivation for actual boundary flows:
`F1 : BoundaryFlow 𝒞1` is the single-copy flow (one Ising strip with the field `h` at both ends)
and `Fh : BoundaryFlow 𝒞` is the flow of the orbifold theory with the uniform field.  The
field-theoretic inputs are hypotheses:

* `hZ` (Ref. [15]: "With the trivial representation at both ends, the strip trace projects onto
  permutation singlets"): for all `L, β > 0`,
  `Fh.Zstrip L β = orbifoldSum (fun j => exp (-(β * F1.E L j))) N`, i.e.
  `Z_orb,h(L, β) = (1/N!) ∑_σ Tr (σ e^{-βH^{⊗N}})` (see `Orbifold/Singlet.lean`);
* the central charges, `0 < 𝒞1.c` and `𝒞.c = N * 𝒞1.c` (`𝒞1.c = 1/2`, `𝒞.c = N/2` for the Ising
  model, Eq. (20)); the second one is in fact forced by `hZ` (`central_charge_orbifold`);
* the single-copy end values of Ref. [1], only in the final statements: `F1.s0 = -½ log 2` (fixed
  Ising boundary in the infrared) and, for the ultraviolet endpoint, `F1.sB T → 0` as `T → ∞`
  (free Ising boundary, `g_seed = 1`).

Everything else is proved:

* `BoundaryFlow.tendsto_log_Zstrip` — the long-strip limit
  `log Z(L, β) - πcL/(6β) → 2 log z_B(β)` of any flow, from Eq. (19) (`eq19_log`);
* `tendsto_log_Zstrip_ratio`, `tendsto_Zstrip_ratio_zero` — "the last ratio decays as
  `exp[-πL/(8β) + O_β(1)]`", so `Z_h(L, 2β)/Z_h(L, β)² → 0`;
* `singlet_bounds_of_flow`, `tendsto_singlet_ratio_of_flow` — Eq. (S8) for the two flows, and the
  "factor `1/N!` in the limit `L → ∞`": `N! Z_orb,h/Z_h^N → 1`;
* `tendsto_log_Zstrip_orbifold`, `central_charge_orbifold`, `zB_orbifold`,
  `zB_orbifold_eq_orbifoldDegeneracy` — `z_orb,h(β) = z_h(β)^N/√N!` (and `c = N c₁`), which is
  the degeneracy formula `g_seed^N dim R/√N!` of Ref. [15] with `g_seed` replaced by `z_h(β)`;
* `sB_orbifold`, `s0_orbifold`, `tendsto_sB_orbifold_atTop`, `entropy_loss_orbifold` —
  `s_B(T) = N s_h(T) - ½ log N!` for all `T > 0` (Eq. (8)), at `T ↓ 0`, at `T → ∞`, and the
  cancellation of the factorial term between two points of the flow;
* `sUV_of_singlet_projection`, `sB_le_sUV_of_singlet_projection`, `s0_of_singlet_projection`,
  `tendsto_entropy_loss_of_singlet_projection`, `eq22_of_singlet_projection` — the two endpoints
  `s_UV = -½ log N!` and `s_B(0) = -(N/2) log 2 - ½ log N!` of the uniform-field flow, its
  entropy loss `(N/2) log 2`, and **Eq. (22)** for any set of flows containing it.

`Zstrip_eq_orbifoldSum_one` records that the hypothesis `hZ` is satisfied by `Fh = F1` for
`N = 1`, where all these statements reduce to identities.

## Conditional forms of Eq. (22) (earlier versions, kept because they are cited elsewhere)

* `s0_of_uniform_field`, `eq22_of_flows` — Eq. (22) for a set of flows containing a flow whose
  entropy is *assumed* to be `N sh(T) - ½ log N!` for some function `sh` (hypothesis `hsB`).
  In these two theorems `sh` is a free function, not the entropy of a single-copy flow, and the
  identity `hsB` is not derived; their lower bound is therefore little more than a restatement of
  its hypotheses.  The derivation of `hsB` from (S8) is `sB_orbifold`, and the corresponding
  versions of the two theorems are `s0_of_singlet_projection` and `eq22_of_singlet_projection`.

## Complements

Small statements of p. 4 and Sec. S6 that `Orbifold/Main.lean` leaves implicit:
`replica_genus`, `single_interval_genus`, `spin_structure_factor`, `log_factorial_le`,
`tendsto_ratio_zero'` (with eventual positivity only), and `coefficient_lt_one_impossible`
(the optimality remark for every `α < 1`, including negative `α`).
-/

open Real Filter Topology

namespace ImpurityBound.BoundaryFlow

variable {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞)

/-- **Long-strip limit of Eq. (19).**  At fixed `β > 0`,
`log Z(L, β) - πcL/(6β) → 2 log z_B(β)` as `L → ∞`: up to corrections that the bulk gap
suppresses exponentially in `L/β` (`eq19_log`), the strip partition function is the bulk free
energy times one factor `z_B(β)` for each end.  This is the sense in which the paper "takes
`L → ∞` at fixed `β`" to read off boundary factors (Sec. S6). -/
theorem tendsto_log_Zstrip {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun L => Real.log (F.Zstrip L β) - π * 𝒞.c * L / (6 * β)) atTop
      (𝓝 (2 * Real.log (F.zB β))) := by
  have hgap := 𝒞.gap_pos
  -- the upper bound of `eq19_log` tends to zero
  have hup : Tendsto (fun L : ℝ => Real.exp (2 * (𝒞.I3 + 𝒞.c - π * 𝒞.c / 12))
      * Real.exp (-(2 * π * (L / β - 1) * 𝒞.gap))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => 2 * π * (L / β - 1) * 𝒞.gap) atTop atTop := by
      have h2 : Tendsto (fun L : ℝ => 2 * π * 𝒞.gap / β * L + -(2 * π * 𝒞.gap)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity))
      refine h2.congr fun L => ?_
      field_simp
      ring
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (Real.exp (2 * (𝒞.I3 + 𝒞.c - π * 𝒞.c / 12)))
  have hsq : Tendsto (fun L => Real.log (F.Zstrip L β) - π * 𝒞.c * L / (6 * β)
      - 2 * Real.log (F.zB β)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop β] with L hL using (F.eq19_log hβ hL).1
    · filter_upwards [eventually_ge_atTop β] with L hL using (F.eq19_log hβ hL).2
  simpa using hsq.add_const (2 * Real.log (F.zB β))

end ImpurityBound.BoundaryFlow

namespace ImpurityBound.Orbifold

variable {𝒞 : BulkCFT}

/-- **Eq. (21), lower bound, from Eq. (3).**  In a bulk theory with `c = N/2`, if some boundary
flow has entropy at most `s_UV = -½ log N!` at some temperature (e.g. the UV fixed point itself,
or any flow starting from it), then `I⁽³⁾(x) ≥ ½ log N! - (½ - log(2x)/9) N`. -/
theorem I3fun_ge_of_flow (N : ℕ) (hc : 𝒞.c = N / 2) (F : BoundaryFlow 𝒞) (W : TwistData 𝒞)
    {T x : ℝ} (hT : 0 < T) (hx0 : 0 < x) (hx1 : x < 1)
    (hUV : F.sB T ≤ -(1 / 2) * Real.log (N.factorial : ℝ)) :
    1 / 2 * Real.log (N.factorial : ℝ) - (1 / 2 - Real.log (2 * x) / 9) * N ≤ W.I3fun x := by
  obtain ⟨h1, h2⟩ := main_theorem F W hT hx0 hx1
  refine I3_ge_of_main_bound N ?_
  rw [hc] at h1 h2
  linarith

/-- Eq. (21), lower bound, for the conformal UV boundary with degeneracy
`g = 1/√N!` (Eq. (20)). -/
theorem I3fun_ge_of_conformal (N : ℕ) (hc : 𝒞.c = N / 2) (F : BoundaryFlow 𝒞) (W : TwistData 𝒞)
    (hg : ∀ β : ℝ, 0 < β → F.zB β = orbifoldDegeneracy 1 1 N)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 / 2 * Real.log (N.factorial : ℝ) - (1 / 2 - Real.log (2 * x) / 9) * N ≤ W.I3fun x := by
  refine I3fun_ge_of_flow N hc F W one_pos hx0 hx1 ?_
  rw [F.sB_of_conformal hg one_pos, sUV_eq]

/-- **Eq. (22), upper bound, from Eq. (3).**  For *every* boundary flow of a bulk theory with
`c = N/2` and `I⁽³⁾(1/2) ≤ ½ log N! + C N`, the entropy lost between `s_UV = -½ log N!` and zero
temperature is at most `(C + ½) N`: the factorial terms cancel. -/
theorem entropy_loss_le_of_flow (N : ℕ) (hc : 𝒞.c = N / 2) (F : BoundaryFlow 𝒞) {C : ℝ}
    (hI3 : 𝒞.I3 ≤ 1 / 2 * Real.log (N.factorial : ℝ) + C * N) :
    -(1 / 2) * Real.log (N.factorial : ℝ) - F.s0 ≤ (C + 1 / 2) * N := by
  refine entropy_loss_le N hI3 ?_
  have h := F.s0_ge
  rw [hc] at h
  exact h

/-- The residual entropy of a flow whose entropy is **assumed** to have the form
`s_B(T) = N sh(T) - ½ log N!`: if `sh → -½ log 2` as `T ↓ 0`, then
`s_B(0) = -(N/2) log 2 - ½ log N!`, i.e. `-½ log N! - s_B(0) = (N/2) log 2`.

Caveat: here `sh : ℝ → ℝ` is an arbitrary function and the identity `hsB` is a hypothesis; it is
*not* derived, and `sh` is not tied to any single-copy boundary flow.  The proof is uniqueness of
limits (the hypothesis `hUV` plays no role in the conclusion), and for `N ≥ 1` the existence of
an `sh` satisfying `hsB` and `hIR` is equivalent to the conclusion.  The paper's derivation of
`hsB` from the singlet projection (S8), with `sh = F1.sB` the boundary entropy of an actual
single-copy flow, is `sB_orbifold`; the corresponding version of this theorem is
`s0_of_singlet_projection`. -/
theorem s0_of_uniform_field (N : ℕ) (F : BoundaryFlow 𝒞) {sh : ℝ → ℝ}
    (hsB : ∀ T, 0 < T → F.sB T = N * sh T - 1 / 2 * Real.log (N.factorial : ℝ))
    (hUV : Tendsto sh atTop (𝓝 0)) (hIR : Tendsto sh (𝓝[>] 0) (𝓝 (-(1 / 2) * Real.log 2))) :
    -(1 / 2) * Real.log (N.factorial : ℝ) - F.s0 = N / 2 * Real.log 2 := by
  obtain ⟨-, h0, h⟩ := entropy_loss_uniform_field N hsB hUV hIR
  have hs0 : F.s0 = -(N / 2 : ℝ) * Real.log 2 - 1 / 2 * Real.log (N.factorial : ℝ) :=
    tendsto_nhds_unique F.tendsto_sB h0
  rw [hs0]
  exact h

/-- **Eq. (22), conditional form**, for a set `flows` of boundary flows of a bulk theory with
`c = N/2` that contains a flow `Fh` whose entropy is **assumed** to be `N sh(T) - ½ log N!`
(hypothesis `hsB`) for some function `sh` with the Ising end values:
`(N/2) log 2 ≤ sup_B [s_UV - s_B(0)] ≤ (C + ½) N`.

Caveat: the upper bound is Eq. (3) for every flow of the set (`BoundaryFlow.s0_ge`), but the
lower bound only restates the assumptions on `Fh` (see `s0_of_uniform_field`): `sh` is a free
function and `hsB` is not derived here.  The derivation of `hsB` from the singlet projection (S8)
is `sB_orbifold`, and the form of Eq. (22) in which `hsB` is replaced by the singlet-projection
input of Ref. [15] for an actual single-copy flow is `eq22_of_singlet_projection`. -/
theorem eq22_of_flows (N : ℕ) (hc : 𝒞.c = N / 2) {C : ℝ}
    (hI3 : 𝒞.I3 ≤ 1 / 2 * Real.log (N.factorial : ℝ) + C * N)
    (flows : Set (BoundaryFlow 𝒞)) (Fh : BoundaryFlow 𝒞) (hFh : Fh ∈ flows) {sh : ℝ → ℝ}
    (hsB : ∀ T, 0 < T → Fh.sB T = N * sh T - 1 / 2 * Real.log (N.factorial : ℝ))
    (hUV : Tendsto sh atTop (𝓝 0)) (hIR : Tendsto sh (𝓝[>] 0) (𝓝 (-(1 / 2) * Real.log 2))) :
    (N / 2 : ℝ) * Real.log 2
        ≤ sSup ((fun F : BoundaryFlow 𝒞 => -(1 / 2) * Real.log (N.factorial : ℝ) - F.s0) '' flows) ∧
    sSup ((fun F : BoundaryFlow 𝒞 => -(1 / 2) * Real.log (N.factorial : ℝ) - F.s0) '' flows)
        ≤ (C + 1 / 2) * N := by
  refine eq22 N _ hI3 ?_ ?_
  · exact ⟨Fh, hFh, s0_of_uniform_field N Fh hsB hUV hIR⟩
  · rintro l ⟨F, -, rfl⟩
    refine ⟨F.s0, rfl, ?_⟩
    have h := F.s0_ge
    rw [hc] at h
    exact h

/-! ### Complements to Sec. S6 -/

/-- "The `n`-sheeted replica surface for two intervals has genus `g = n - 1`": Riemann–Hurwitz
for an `n`-sheeted cover of the sphere fully branched over four points,
`2 - 2g = 2n - 4(n-1)`. -/
theorem replica_genus {n g : ℤ} (h : 2 - 2 * g = 2 * n - 4 * (n - 1)) : g = n - 1 := by
  linarith

/-- "The single-interval surfaces are spheres": two branch points, `2 - 2g = 2n - 2(n-1)`. -/
theorem single_interval_genus {n g : ℤ} (h : 2 - 2 * g = 2 * n - 2 * (n - 1)) : g = 0 := by
  linarith

/-- "The spin sum has `2^{2G}` terms and normalization `2^{-G}`": the resulting factor `2^G` is
at most `4^N` when `G ≤ 2N`, hence `exp[O(N)]`. -/
theorem spin_structure_factor {G N : ℕ} (hG : G ≤ 2 * N) :
    (2 : ℝ) ^ (2 * G) * ((2 : ℝ) ^ G)⁻¹ = 2 ^ G ∧ (2 : ℝ) ^ G ≤ 4 ^ N := by
  constructor
  · rw [two_mul, pow_add]
    field_simp
  · calc (2 : ℝ) ^ G ≤ 2 ^ (2 * N) := pow_le_pow_right₀ (by norm_num) hG
      _ = 4 ^ N := by rw [pow_mul]; norm_num

/-- `log N! ≤ N log N`: together with `log_factorial_ge`, "the initial entropy has magnitude of
order `N log N`". -/
theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    have h2 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    calc Real.log (N.factorial : ℝ) ≤ Real.log ((N : ℝ) ^ N) := Real.log_le_log h2 h1
      _ = N * Real.log N := Real.log_pow N N

/-- `tendsto_ratio_zero` with only eventual positivity of the partition functions. -/
theorem tendsto_ratio_zero' {Z : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {c β : ℝ} (hc : 0 < c) (hβpos : 0 < β)
    (hZpos : ∀ᶠ L in atTop, 0 < Z L β ∧ 0 < Z L (2 * β))
    (hβ : Tendsto (fun L => Real.log (Z L β) - π * c * L / (6 * β)) atTop (𝓝 (2 * Real.log (z β))))
    (h2β : Tendsto (fun L => Real.log (Z L (2 * β)) - π * c * L / (6 * (2 * β))) atTop
      (𝓝 (2 * Real.log (z (2 * β))))) :
    Tendsto (fun L => Z L (2 * β) / Z L β ^ 2) atTop (𝓝 0) := by
  have hlog := tendsto_log_ratio hβ h2β
  have hlin : Tendsto (fun L : ℝ => π * c * L / (4 * β)) atTop atTop := by
    have hk : 0 < π * c / (4 * β) := by positivity
    refine (tendsto_id.const_mul_atTop hk).congr fun L => ?_
    simp only [id]
    ring
  have hneg : Tendsto (fun L => Real.log (Z L (2 * β)) - 2 * Real.log (Z L β)) atTop atBot := by
    have hpos : Tendsto (fun L => π * c * L / (4 * β)
        + -(Real.log (Z L (2 * β)) - 2 * Real.log (Z L β) + π * c * L / (4 * β))) atTop atTop :=
      hlin.atTop_add hlog.neg
    refine (tendsto_neg_atTop_atBot.comp hpos).congr fun L => ?_
    simp only [Function.comp]
    ring
  refine (Real.tendsto_exp_atBot.comp hneg).congr' ?_
  filter_upwards [hZpos] with L hL
  simp only [Function.comp]
  have h2 : Real.exp (2 * Real.log (Z L β)) = Z L β ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hL.1]
    ring
  rw [Real.exp_sub, Real.exp_log hL.2, h2]

/-- The optimality remark after Eq. (22) for *every* `α < 1` (including negative `α`): given
`I⁽³⁾ = ½ log N! + O(N)`, no bound `s_B ≥ -α I⁽³⁾ - K c` with `α < 1` can hold for all `N` at the
UV boundary (`s_UV = -½ log N!`, `c = N/2`). -/
theorem coefficient_lt_one_impossible {α K C : ℝ} (hα1 : α < 1) (I3 : ℕ → ℝ)
    (hI3 : ∀ N : ℕ, |I3 N - 1 / 2 * Real.log (N.factorial : ℝ)| ≤ C * N) :
    ¬ ∀ N : ℕ, -α * I3 N - K * ((N : ℝ) / 2) ≤ -(1 / 2) * Real.log (N.factorial : ℝ) := by
  intro h
  -- from the hypothesis: (1 - α)/2 * log N! ≤ (|α| C + K/2) N for all N
  have key : ∀ N : ℕ, (1 - α) / 2 * Real.log (N.factorial : ℝ) ≤ (|α| * C + K / 2) * N := by
    intro N
    have h1 := h N
    have h2 := abs_le.mp (hI3 N)
    have h3 : α * (I3 N - 1 / 2 * Real.log (N.factorial : ℝ)) ≤ |α| * (C * N) := by
      calc α * (I3 N - 1 / 2 * Real.log (N.factorial : ℝ))
          ≤ |α * (I3 N - 1 / 2 * Real.log (N.factorial : ℝ))| := le_abs_self _
        _ = |α| * |I3 N - 1 / 2 * Real.log (N.factorial : ℝ)| := abs_mul _ _
        _ ≤ |α| * (C * N) := mul_le_mul_of_nonneg_left (hI3 N) (abs_nonneg α)
    nlinarith
  -- but log N! ≥ N log N - N grows faster than linearly
  have hpos : 0 < (1 - α) / 2 := by linarith
  set B : ℝ := (|α| * C + K / 2) / ((1 - α) / 2) with hB
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (B + 2))
  have hN0 : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hN
  have hlogN : B + 2 < Real.log N := (Real.lt_log_iff_exp_lt hN0).2 hN
  have hge := log_factorial_ge N
  have hk := key N
  have hk' : Real.log (N.factorial : ℝ) ≤ B * N := by
    rw [hB, div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  nlinarith

/-! ### The singlet projection (S8) for boundary flows: `s_B = N s_h - ½ log N!`

Throughout this section `F1 : BoundaryFlow 𝒞1` is the single-copy flow (one Ising strip with the
boundary field `h` at both ends), `Fh : BoundaryFlow 𝒞` is the flow of the orbifold theory with
the uniform field, and `hZ` is the input of Ref. [15]: the strip trace of `Fh` is the projection
onto permutation singlets of `N` copies of the strip of `F1`. -/

section SingletProjection

variable {𝒞1 : BulkCFT}

/-- The boundary entropy `F.sB` of a flow is the functional `boundaryEntropy` (Eq. (8)) of
`Orbifold/Main.lean`, evaluated on the boundary partition function `F.zB`. -/
theorem sB_eq_boundaryEntropy (F : BoundaryFlow 𝒞) (T : ℝ) :
    F.sB T = boundaryEntropy F.zB T := rfl

/-- `Z(L, 2β) = ∑ⱼ (e^{-βEⱼ})²`: the strip partition function at `2β` is the second power sum of
the Boltzmann weights at `β` (so that `Tr ρ² = Z(L, 2β)/Z(L, β)²`). -/
theorem tsum_gibbs_sq (F : BoundaryFlow 𝒞) (L β : ℝ) :
    ∑' j : F.κ L, Real.exp (-(β * F.E L j)) ^ 2 = F.Zstrip L (2 * β) := by
  unfold BoundaryFlow.Zstrip
  refine tsum_congr fun j => ?_
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- "The last ratio decays as `exp[-πL/(8β) + O_β(1)]` by the bulk free energy of the Ising
strip" (Sec. S6), for an arbitrary boundary flow: `log [Z(L,2β)/Z(L,β)²] + πcL/(4β)` converges as
`L → ∞`, to `2 log z_B(2β) - 4 log z_B(β)`.  For `c = 1/2` the exponent is `-πL/(8β)`. -/
theorem tendsto_log_Zstrip_ratio (F : BoundaryFlow 𝒞) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun L => Real.log (F.Zstrip L (2 * β)) - 2 * Real.log (F.Zstrip L β)
        + π * 𝒞.c * L / (4 * β)) atTop
      (𝓝 (2 * Real.log (F.zB (2 * β)) - 4 * Real.log (F.zB β))) :=
  tendsto_log_ratio (Z := F.Zstrip) (z := F.zB) (F.tendsto_log_Zstrip hβ)
    (F.tendsto_log_Zstrip (by positivity))

/-- Hence `Tr ρ² = Z(L, 2β)/Z(L, β)² → 0` as `L → ∞`, for any boundary flow of a bulk theory with
`c > 0`. -/
theorem tendsto_Zstrip_ratio_zero (F : BoundaryFlow 𝒞) (hc : 0 < 𝒞.c) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun L => F.Zstrip L (2 * β) / F.Zstrip L β ^ 2) atTop (𝓝 0) :=
  tendsto_ratio_zero' (Z := F.Zstrip) (z := F.zB) hc hβ
    (by filter_upwards [eventually_gt_atTop 0] with L hL using
      ⟨F.Zstrip_pos hL hβ, F.Zstrip_pos hL (by positivity)⟩)
    (F.tendsto_log_Zstrip hβ) (F.tendsto_log_Zstrip (by positivity))

/-- **Eq. (S8) for boundary flows**: if at `(L, β)` the strip trace of `Fh` is the singlet
projection of `N` copies of the strip of `F1` (hypothesis `hZ`, Ref. [15]), then
`1 ≤ N! Z_orb,h(L,β) / Z_h(L,β)^N ≤ 1 + (N! - 1) Z_h(L,2β) / Z_h(L,β)²`. -/
theorem singlet_bounds_of_flow (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    {L β : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hZ : Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N) :
    1 ≤ (N.factorial : ℝ) * Fh.Zstrip L β / F1.Zstrip L β ^ N ∧
    (N.factorial : ℝ) * Fh.Zstrip L β / F1.Zstrip L β ^ N
      ≤ 1 + ((N.factorial : ℝ) - 1) * (F1.Zstrip L (2 * β) / F1.Zstrip L β ^ 2) := by
  have h := singlet_bounds (w := fun j : F1.κ L => Real.exp (-(β * F1.E L j)))
    (fun j => (Real.exp_pos _).le) (F1.summable_gibbs L β hL hβ) (F1.Zstrip_pos hL hβ) N
  rw [tsum_gibbs_sq, ← hZ] at h
  exact h

/-- "The projection onto permutation singlets contributes a factor `1/N!` to the strip partition
function in the limit `L → ∞` at fixed `N`" (p. 4): `N! Z_orb,h(L,β) / Z_h(L,β)^N → 1`, by (S8)
and the decay of `Z_h(L,2β)/Z_h(L,β)²`. -/
theorem tendsto_singlet_ratio_of_flow (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    (hc1 : 0 < 𝒞1.c)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun L => (N.factorial : ℝ) * Fh.Zstrip L β / F1.Zstrip L β ^ N) atTop (𝓝 1) := by
  have hup : Tendsto (fun L => 1 + ((N.factorial : ℝ) - 1)
      * (F1.Zstrip L (2 * β) / F1.Zstrip L β ^ 2)) atTop (𝓝 1) := by
    simpa using ((tendsto_Zstrip_ratio_zero F1 hc1 hβ).const_mul
      ((N.factorial : ℝ) - 1)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
      using (singlet_bounds_of_flow N F1 Fh hL hβ (hZ L β hL hβ)).1
  · filter_upwards [eventually_gt_atTop 0] with L hL
      using (singlet_bounds_of_flow N F1 Fh hL hβ (hZ L β hL hβ)).2

/-- Long-strip asymptotics of the orbifold strip, from (S8) and the single-copy asymptotics
alone (no assumption on the central charge of the orbifold theory):
`log Z_orb,h(L,β) - N πc₁L/(6β) → 2 log (z_h(β)^N/√N!)`. -/
theorem tendsto_log_Zstrip_orbifold (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    (hc1 : 0 < 𝒞1.c)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun L => Real.log (Fh.Zstrip L β) - N * (π * 𝒞1.c * L / (6 * β))) atTop
      (𝓝 (2 * Real.log (F1.zB β ^ N / √(N.factorial : ℝ)))) := by
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  have hz1 := F1.zB_pos hβ
  have hlogq : Tendsto (fun L => Real.log ((N.factorial : ℝ) * Fh.Zstrip L β
      / F1.Zstrip L β ^ N)) atTop (𝓝 0) := by
    have h := (tendsto_singlet_ratio_of_flow N F1 Fh hc1 hZ hβ).log one_ne_zero
    rwa [Real.log_one] at h
  -- `log Z_orb = N log Z_h + log (N! Z_orb/Z_h^N) - log N!`
  have h2 := ((F1.tendsto_log_Zstrip hβ).const_mul (N : ℝ)).add
    (hlogq.sub_const (Real.log (N.factorial : ℝ)))
  have hlim : 2 * Real.log (F1.zB β ^ N / √(N.factorial : ℝ))
      = (N : ℝ) * (2 * Real.log (F1.zB β)) + (0 - Real.log (N.factorial : ℝ)) := by
    rw [Real.log_div (pow_pos hz1 N).ne' (Real.sqrt_pos.mpr hfac).ne', Real.log_pow,
      Real.log_sqrt hfac.le]
    ring
  rw [hlim]
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hZh := Fh.Zstrip_pos hL hβ
  have hZ1 := F1.Zstrip_pos hL hβ
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hfac.ne' hZh.ne', Real.log_pow]
  ring

/-- The central charge of the orbifold theory is forced by the singlet projection: `c = N c₁`
(`c = N/2` for Ising copies, Eq. (20)).  Thus the hypothesis `hc` of the theorems below is not an
independent assumption; it is kept in their statements for readability. -/
theorem central_charge_orbifold (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    (hc1 : 0 < 𝒞1.c)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N) :
    𝒞.c = N * 𝒞1.c := by
  have h1 := Fh.tendsto_log_Zstrip one_pos
  have h2 := tendsto_log_Zstrip_orbifold N F1 Fh hc1 hZ one_pos
  -- the difference of the two asymptotic forms is linear in `L` and converges
  have h3 : Tendsto (fun L : ℝ => π * (𝒞.c - N * 𝒞1.c) / 6 * L) atTop
      (𝓝 (2 * Real.log (F1.zB 1 ^ N / √(N.factorial : ℝ)) - 2 * Real.log (Fh.zB 1))) := by
    refine (h2.sub h1).congr fun L => ?_
    ring
  by_contra hne
  have ha : π * (𝒞.c - N * 𝒞1.c) / 6 ≠ 0 :=
    div_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.2 hne)) (by norm_num)
  rcases lt_or_gt_of_ne ha with h | h
  · exact not_tendsto_nhds_of_tendsto_atBot (tendsto_id.const_mul_atTop_of_neg h) _ h3
  · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_id.const_mul_atTop h) _ h3

/-- "Taking `L → ∞` at fixed `N` and `β` gives `z_orb,h(β) = z_h(β)^N/√N!`" (Sec. S6), for
boundary flows.  `F1` is a flow of a single-copy theory with `c₁ > 0`, `Fh` a flow of a theory
with `c = N c₁`, and `hZ` is the singlet-projection input of Ref. [15]:
`Z_orb,h(L, β) = (1/N!) ∑_σ Tr (σ e^{-βH^{⊗N}})` for all `L, β > 0`.  The proof compares the
long-strip limits (`BoundaryFlow.tendsto_log_Zstrip`) of the two flows through (S8). -/
theorem zB_orbifold (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    (hc1 : 0 < 𝒞1.c) (hc : 𝒞.c = N * 𝒞1.c)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N)
    {β : ℝ} (hβ : 0 < β) :
    Fh.zB β = F1.zB β ^ N / √(N.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  have h1 := Fh.tendsto_log_Zstrip hβ
  have h2 := tendsto_log_Zstrip_orbifold N F1 Fh hc1 hZ hβ
  have hfun : (fun L => Real.log (Fh.Zstrip L β) - π * 𝒞.c * L / (6 * β))
      = fun L => Real.log (Fh.Zstrip L β) - N * (π * 𝒞1.c * L / (6 * β)) := by
    funext L
    rw [hc]
    ring
  rw [hfun] at h1
  have hlim := tendsto_nhds_unique h1 h2
  exact Real.log_injOn_pos (Set.mem_Ioi.2 (Fh.zB_pos hβ))
    (Set.mem_Ioi.2 (div_pos (pow_pos (F1.zB_pos hβ) N) (Real.sqrt_pos.mpr hfac)))
    (by linarith)

/-- `zB_orbifold` in terms of the degeneracy formula `g = g_seed^N dim R/√N!` of Ref. [15]
(`orbifoldDegeneracy`, trivial representation): at every temperature the boundary partition
function of the uniform-field flow is that formula with `g_seed` replaced by `z_h(β)`. -/
theorem zB_orbifold_eq_orbifoldDegeneracy (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    (hc1 : 0 < 𝒞1.c) (hc : 𝒞.c = N * 𝒞1.c)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N)
    {β : ℝ} (hβ : 0 < β) :
    Fh.zB β = orbifoldDegeneracy (F1.zB β) 1 N := by
  rw [zB_orbifold N F1 Fh hc1 hc hZ hβ, orbifoldDegeneracy, Nat.cast_one, mul_one]

/-- "Equation (8) then gives `s_B(T) = N s_h(T) - ½ log(N!)`" (Sec. S6; p. 4: "This shifts the
entropy at each end by `-½ log(N!)` throughout the flow"), for boundary flows: `F1.sB` is the
boundary entropy of the single-copy flow and `Fh.sB` that of the uniform-field flow of the
orbifold theory.  This is the identity that `s0_of_uniform_field` and `eq22_of_flows` take as
their hypothesis `hsB`; here it is derived from the singlet projection `hZ` of Ref. [15] through
(S8) and `zB_orbifold`. -/
theorem sB_orbifold (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    (hc1 : 0 < 𝒞1.c) (hc : 𝒞.c = N * 𝒞1.c)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N)
    {T : ℝ} (hT : 0 < T) :
    Fh.sB T = N * F1.sB T - 1 / 2 * Real.log (N.factorial : ℝ) := by
  have e1 : Fh.sB T = boundaryEntropy (fun β => F1.zB β ^ N / √(N.factorial : ℝ)) T := by
    unfold BoundaryFlow.sB boundaryEntropy
    congr 1
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [lt_mem_nhds hT] with T' hT'
    unfold BoundaryFlow.FB
    rw [zB_orbifold N F1 Fh hc1 hc hZ (one_div_pos.2 hT')]
  rw [e1, boundaryEntropy_orbifold N (zh := F1.zB) (fun β hβ => F1.zB_pos hβ)
    (fun β hβ => F1.zB_differentiable β hβ) hT, sB_eq_boundaryEntropy]

/-- The residual entropies obey the same relation: `s_B(0) = N s_h(0) - ½ log N!`. -/
theorem s0_orbifold (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    (hc1 : 0 < 𝒞1.c) (hc : 𝒞.c = N * 𝒞1.c)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N) :
    Fh.s0 = N * F1.s0 - 1 / 2 * Real.log (N.factorial : ℝ) := by
  have h : Tendsto Fh.sB (𝓝[>] 0) (𝓝 (N * F1.s0 - 1 / 2 * Real.log (N.factorial : ℝ))) := by
    refine ((F1.tendsto_sB.const_mul (N : ℝ)).sub_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
      using (sB_orbifold N F1 Fh hc1 hc hZ hT).symm
  exact tendsto_nhds_unique Fh.tendsto_sB h

/-- The high-temperature end: if the single-copy entropy tends to `s` as `T → ∞`, the entropy of
the uniform-field flow tends to `N s - ½ log N!`. -/
theorem tendsto_sB_orbifold_atTop (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    (hc1 : 0 < 𝒞1.c) (hc : 𝒞.c = N * 𝒞1.c)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N)
    {s : ℝ} (hUV : Tendsto F1.sB atTop (𝓝 s)) :
    Tendsto Fh.sB atTop (𝓝 (N * s - 1 / 2 * Real.log (N.factorial : ℝ))) := by
  refine ((hUV.const_mul (N : ℝ)).sub_const _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
    using (sB_orbifold N F1 Fh hc1 hc hZ hT).symm

/-- "The factorial term cancels between the two endpoints, leaving `N` times the single-copy
loss": the entropy lost by the uniform-field flow between temperature `T` and zero temperature is
`N` times that of the single-copy flow. -/
theorem entropy_loss_orbifold (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    (hc1 : 0 < 𝒞1.c) (hc : 𝒞.c = N * 𝒞1.c)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N)
    {T : ℝ} (hT : 0 < T) :
    Fh.sB T - Fh.s0 = N * (F1.sB T - F1.s0) := by
  rw [sB_orbifold N F1 Fh hc1 hc hZ hT, s0_orbifold N F1 Fh hc1 hc hZ]
  ring

/-- The ultraviolet endpoint of the uniform-field flow is the fixed point of Eq. (20): for Ising
copies (`c₁ = 1/2`, `c = N/2`), if the single-copy entropy tends to `0` as `T → ∞` (free Ising
boundary, `g_seed = 1`), then `s_B(T) → s_UV = -½ log N!`.  Inputs: the singlet projection `hZ`
of Ref. [15] and the single-copy ultraviolet value `hUV`. -/
theorem sUV_of_singlet_projection (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    (hc1 : 𝒞1.c = 1 / 2) (hc : 𝒞.c = N / 2)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N)
    (hUV : Tendsto F1.sB atTop (𝓝 0)) :
    Tendsto Fh.sB atTop (𝓝 (-(1 / 2) * Real.log (N.factorial : ℝ))) := by
  have h := tendsto_sB_orbifold_atTop N F1 Fh (by rw [hc1]; norm_num) (by rw [hc, hc1]; ring)
    hZ hUV
  have he : (N : ℝ) * 0 - 1 / 2 * Real.log (N.factorial : ℝ)
      = -(1 / 2) * Real.log (N.factorial : ℝ) := by ring
  rwa [he] at h

/-- The uniform-field flow never exceeds the ultraviolet value: `s_B(T) ≤ s_UV = -½ log N!` for
every `T > 0`, because the single-copy entropy increases with `T` (thermal g-theorem,
`BoundaryFlow.sB_monotoneOn`) towards its limit `0`.  In particular `Fh` satisfies the hypothesis
`hUV` of `I3fun_ge_of_flow` (Eq. (21), lower bound) at every temperature. -/
theorem sB_le_sUV_of_singlet_projection (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    (hc1 : 𝒞1.c = 1 / 2) (hc : 𝒞.c = N / 2)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N)
    (hUV : Tendsto F1.sB atTop (𝓝 0)) {T : ℝ} (hT : 0 < T) :
    Fh.sB T ≤ -(1 / 2) * Real.log (N.factorial : ℝ) := by
  have h1 : F1.sB T ≤ 0 := by
    refine ge_of_tendsto hUV ?_
    filter_upwards [eventually_ge_atTop T] with T' hT'
      using F1.sB_monotoneOn hT (lt_of_lt_of_le hT hT') hT'
  have h2 : (N : ℝ) * F1.sB T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos N.cast_nonneg h1
  rw [sB_orbifold N F1 Fh (by rw [hc1]; norm_num) (by rw [hc, hc1]; ring) hZ hT]
  linarith

/-- **The residual entropy of the uniform-field flow** (lower bound of Eq. (22)): for Ising copies
(`c₁ = 1/2`, `c = N/2`), if the single-copy flow `F1` ends at the fixed Ising boundary,
`s_h(0) = -½ log 2` [1], then `s_B(0) = -(N/2) log 2 - ½ log N!`, i.e. the entropy lost from
`s_UV = -½ log N!` is `(N/2) log 2`.

This is `s0_of_uniform_field` with the free function `sh` replaced by the entropy `F1.sB` of an
actual single-copy flow and with the hypothesis `hsB` derived (`sB_orbifold`): the only inputs
are the singlet projection `hZ` of Ref. [15], the central charges, and the single-copy infrared
value `hIR` of Ref. [1].  (A general seed theory with `c₁ > 0` is covered by `s0_orbifold`.) -/
theorem s0_of_singlet_projection (N : ℕ) (F1 : BoundaryFlow 𝒞1) (Fh : BoundaryFlow 𝒞)
    (hc1 : 𝒞1.c = 1 / 2) (hc : 𝒞.c = N / 2)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N)
    (hIR : F1.s0 = -(1 / 2) * Real.log 2) :
    -(1 / 2) * Real.log (N.factorial : ℝ) - Fh.s0 = N / 2 * Real.log 2 := by
  rw [s0_orbifold N F1 Fh (by rw [hc1]; norm_num) (by rw [hc, hc1]; ring) hZ, hIR]
  ring

/-- The entropy released by the uniform-field flow over its whole course,
`lim_{T → ∞} [s_B(T) - s_B(0)] = (N/2) log 2`: "`N` times the single-copy loss of `½ log 2`".
Inputs: the singlet projection `hZ` [15] and the two end values of the single-copy Ising flow,
`s_h(∞) = 0` (free) and `s_h(0) = -½ log 2` (fixed) [1]. -/
theorem tendsto_entropy_loss_of_singlet_projection (N : ℕ) (F1 : BoundaryFlow 𝒞1)
    (Fh : BoundaryFlow 𝒞) (hc1 : 𝒞1.c = 1 / 2) (hc : 𝒞.c = N / 2)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N)
    (hUV : Tendsto F1.sB atTop (𝓝 0)) (hIR : F1.s0 = -(1 / 2) * Real.log 2) :
    Tendsto (fun T => Fh.sB T - Fh.s0) atTop (𝓝 (N / 2 * Real.log 2)) := by
  have h := (sUV_of_singlet_projection N F1 Fh hc1 hc hZ hUV).sub_const Fh.s0
  rwa [s0_of_singlet_projection N F1 Fh hc1 hc hZ hIR] at h

/-- **Eq. (22)** for a set `flows` of boundary flows of the orbifold theory (`c = N/2`,
`I⁽³⁾(1/2) ≤ ½ log N! + C N`) that contains the uniform-field flow `Fh`:
`(N/2) log 2 ≤ sup_B [s_UV - s_B(0)] ≤ (C + ½) N`, with `s_UV = -½ log N!`.

The upper bound is Eq. (3) for every flow of the set (`BoundaryFlow.s0_ge`).  The lower bound is
the entropy loss of `Fh`, derived as in the paper: the strip trace of `Fh` is the singlet
projection of `N` copies of the single-copy Ising strip `F1` (`hZ`, Ref. [15]; `hc1 : c₁ = 1/2`),
whence (S8), `z_orb,h = z_h^N/√N!` (`zB_orbifold`) and `s_B = N s_h - ½ log N!` (`sB_orbifold`),
and the single-copy flow ends at the fixed boundary, `s_h(0) = -½ log 2` (`hIR`, Ref. [1]).
Compared with `eq22_of_flows`, the assumed identity `hsB` for a free function `sh` is replaced
by these inputs.  That `Fh` starts from the ultraviolet fixed point, `s_B(T) → s_UV` as
`T → ∞`, is `sUV_of_singlet_projection`. -/
theorem eq22_of_singlet_projection (N : ℕ) (hc : 𝒞.c = N / 2) {C : ℝ}
    (hI3 : 𝒞.I3 ≤ 1 / 2 * Real.log (N.factorial : ℝ) + C * N)
    (flows : Set (BoundaryFlow 𝒞)) (Fh : BoundaryFlow 𝒞) (hFh : Fh ∈ flows)
    (F1 : BoundaryFlow 𝒞1) (hc1 : 𝒞1.c = 1 / 2)
    (hZ : ∀ L β : ℝ, 0 < L → 0 < β →
      Fh.Zstrip L β = orbifoldSum (fun j : F1.κ L => Real.exp (-(β * F1.E L j))) N)
    (hIR : F1.s0 = -(1 / 2) * Real.log 2) :
    (N / 2 : ℝ) * Real.log 2
        ≤ sSup ((fun F : BoundaryFlow 𝒞 => -(1 / 2) * Real.log (N.factorial : ℝ) - F.s0) '' flows) ∧
    sSup ((fun F : BoundaryFlow 𝒞 => -(1 / 2) * Real.log (N.factorial : ℝ) - F.s0) '' flows)
        ≤ (C + 1 / 2) * N := by
  refine eq22 N _ hI3 ⟨Fh, hFh, s0_of_singlet_projection N F1 Fh hc1 hc hZ hIR⟩ ?_
  rintro l ⟨F, -, rfl⟩
  exact ⟨F.s0, rfl, hc ▸ F.s0_ge⟩

/-- Consistency of the singlet-projection hypothesis: for `N = 1` it holds with `Fh = F1` (the
projection onto singlets of one copy is the identity), and then `zB_orbifold`, `sB_orbifold`
reduce to identities. -/
theorem Zstrip_eq_orbifoldSum_one (F : BoundaryFlow 𝒞) {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    F.Zstrip L β = orbifoldSum (fun j : F.κ L => Real.exp (-(β * F.E L j))) 1 := by
  have h := permTrace_one (w := fun j : F.κ L => Real.exp (-(β * F.E L j)))
    (fun j => (Real.exp_pos _).le) (F.summable_gibbs L β hL hβ) 1
  rw [pow_one] at h
  unfold orbifoldSum
  rw [Fintype.sum_unique, Equiv.Perm.default_eq, h]
  simp [BoundaryFlow.Zstrip]

end SingletProjection

end ImpurityBound.Orbifold

import Mathlib
import ImpurityBound.Core.LowTemperature
import ImpurityBound.Orbifold.Main

/-!
# Symmetric orbifolds: link to the main theorem, and complements to Sec. S6

`Orbifold/Main.lean` states Eqs. (21) and (22) with Eq. (3) entering as a numerical hypothesis.
Here the same statements are derived for an actual `BoundaryFlow` of a bulk theory with central
charge `c = N/2`, using `main_theorem` (Eq. (3)) and `BoundaryFlow.s0_ge`:

* `I3fun_ge_of_flow`, `I3fun_ge_of_conformal` — Eq. (21), lower bound ("Applying Eq. (3) at the UV
  boundary gives `I⁽³⁾(x) ≥ ½ log N! - O_x(N)`").
* `entropy_loss_le_of_flow` — Eq. (22), upper bound, for every boundary flow of the theory.
* `s0_of_uniform_field`, `eq22_of_flows` — Eq. (22) for a set of flows containing the
  uniform-field flow.

Complements (small statements of p. 4 and Sec. S6 that `Orbifold/Main.lean` leaves implicit):
`replica_genus`, `single_interval_genus`, `spin_structure_factor`, `log_factorial_le`,
`tendsto_ratio_zero'` (with eventual positivity only), and `coefficient_lt_one_impossible`
(the optimality remark for every `α < 1`, including negative `α`).
-/

open Real Filter Topology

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

/-- The residual entropy of the uniform-field flow: if `s_B(T) = N s_h(T) - ½ log N!` and the
single-copy entropy tends to `-½ log 2` (fixed Ising boundary), then
`s_B(0) = -(N/2) log 2 - ½ log N!`, i.e. the loss from `s_UV` is `(N/2) log 2`. -/
theorem s0_of_uniform_field (N : ℕ) (F : BoundaryFlow 𝒞) {sh : ℝ → ℝ}
    (hsB : ∀ T, 0 < T → F.sB T = N * sh T - 1 / 2 * Real.log (N.factorial : ℝ))
    (hUV : Tendsto sh atTop (𝓝 0)) (hIR : Tendsto sh (𝓝[>] 0) (𝓝 (-(1 / 2) * Real.log 2))) :
    -(1 / 2) * Real.log (N.factorial : ℝ) - F.s0 = N / 2 * Real.log 2 := by
  obtain ⟨-, h0, h⟩ := entropy_loss_uniform_field N hsB hUV hIR
  have hs0 : F.s0 = -(N / 2 : ℝ) * Real.log 2 - 1 / 2 * Real.log (N.factorial : ℝ) :=
    tendsto_nhds_unique F.tendsto_sB h0
  rw [hs0]
  exact h

/-- **Eq. (22)** for a set `flows` of boundary flows of a bulk theory with `c = N/2` that contains
the uniform-field flow `Fh`:
`(N/2) log 2 ≤ sup_B [s_UV - s_B(0)] ≤ (C + ½) N`. -/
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

end ImpurityBound.Orbifold

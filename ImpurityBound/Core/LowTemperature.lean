import Mathlib
import ImpurityBound.Core.MainBound
import ImpurityBound.Thermo.HeatCapacity

/-!
# Residual entropy and boundary heat capacity: Eqs. (1), (4), (18), (19) and `C_B → 0`

This file formalizes the section "Residual entropy and boundary heat capacity" of the paper
*Bulk Entanglement Bounds Quantum Impurity Entropy from Below* (page 4), together with the
statements of the introduction that depend on it (Eqs. (1) and (4)) and Secs. S2 and S5 of the
Supplemental Material, for an arbitrary boundary flow `F : BoundaryFlow 𝒞`.

* `sB_monotoneOn` — the thermal g-theorem in the form "`s_B` decreases upon cooling".
* `tendsto_sB`, `s0_ge` — the residual entropy `s_B(0) = lim_{T→0} s_B(T)` exists, is finite, and
  obeys `s_B(0) ≥ -I⁽³⁾(1/2) - c`.
* `eq4` — Eq. (4): `0 ≤ s_B(T₀) - s_B(0) = ∫₀^{T₀} C_B/T dT ≤ s_B(T₀) + I⁽³⁾(1/2) + c`.
* `eq18_integral`, `eq18` — Eq. (18): `F_B(T) = e_B - ∫₀ᵀ s_B = e_B - T s_B(0) + o(T)`.
* `eq19` — Eq. (19), with the prefactor bounded uniformly in `B` and `T` by Eq. (17)
  (`a0_inv_sq_le`).
* `eq1` — Eq. (1): `s_B(T) = ½ lim_{L→∞} [S_BB(L,T) - (πc/3) L T]` (Sec. S2).
* `contDiffOn_log_zB`, `tendsto_CB` — Sec. S5: `log z_B` is `C²` and
  `C_B(T) = β² ∂_β² log z_B(β) → 0` as `T ↓ 0`.
* `crossover_losses` — "An infinite sequence of crossovers is possible only if the entropy lost
  per crossover tends to zero."

## How the proofs go

Nothing is assumed beyond the fields of `BulkCFT` and `BoundaryFlow` (through the theorems of
`Core/VacuumAmplitude.lean` and `Core/MainBound.lean`).

* *Residual entropy, Eq. (18)* (`lowT_residual`): `Thermo/Abstract.lean`'s `residual_entropy`
  applied to `F_B`, which is concave (`g_theorem`), differentiable (`differentiableAt_FB`) and
  has `-F_B' = s_B ≥ -I⁽³⁾(1/2) - c` (`main_bound`, Eq. (3)).  The limits `s_B(0)` and `e_B` are
  *defined* as `limUnder`s (`s0`, `eB`) and shown to be honest limits.
  `tendsto_log_zB` ("Equation (18) then gives `log z_B(β) → s_B(0)`", with `e_B` kept explicit)
  and `tendsto_zB_mul_exp` (the infrared g-factor `g_IR = e^{s_B(0)}`) are restatements.
* *Eq. (19)* (`eq19`): in the closed channel `Z(uβ, β) / (e^{πcu/6} z_B²)` is the Laplace sum
  `∑ᵢ |⟨i|B_β⟩|² e^{-2πuΔᵢ}` divided by its vacuum term (`lowT_Zstrip_ratio_eq`, from Eq. (6) and
  `norm_sq_ψt`), and `a₀(1)⁻²` is the same ratio at `u = 1` (`lowT_a0_inv_sq_eq`); the bulk gap
  gives the tail estimate `laplaceSum_gap_tail_ratio`.  Eq. (17) bounds `a₀(1)⁻²`
  (`a0_inv_sq_le`), and `log x ≤ x - 1` gives the logarithmic form `eq19_log`.
* *Eq. (1)* (`eq1`): Sec. S2, i.e. `strip_entropy_limit` with `G L β = log Z(L, β)` (convex in
  `β`) and `J = 2 log z_B`; the uniform approximation near `β₀ = 1/T` is `lowT_approx`.
* *Sec. S5* (`lowT_heat_capacity`): `heat_capacity_vanishes` applied to the shifted strip
  spectrum `E_n(L) - 2 e_B` and `J(β) = 2 log z_B(β) + 2 β e_B` ("choose the boundary energy so
  that `e_B = 0`"), with `eq19_log` and `tendsto_log_zB` as inputs.  The linear term does not
  change second derivatives (`lowT_iteratedDeriv_two`), and
  `∂_T s_B(T) = β³ ∂_β² log z_B(β)` (`lowT_hasDerivAt_sB`), whence `CB_eq` and `tendsto_CB`.
* *Eq. (4)* (`eq4`): `entropy_loss_integral` (the integrability of `C_B/T` down to `T = 0` is
  part of the conclusion), and `s0_ge` for the upper bound.

Auxiliary lemmas of this file carry the prefix `lowT_`.
-/

open scoped InnerProductSpace ContDiff ComplexConjugate
open Real Filter Topology MeasureTheory

namespace ImpurityBound

namespace BoundaryFlow

variable {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞)

/-! ### Residual entropy and Eq. (18) -/

/-- The thermal g-theorem: the boundary entropy decreases upon cooling. -/
theorem sB_monotoneOn : MonotoneOn F.sB (Set.Ioi 0) := by
  obtain ⟨s, e, -, -, -, h4, -⟩ :=
    residual_entropy F.FB F.g_theorem (fun T hT => F.differentiableAt_FB hT) (-𝒞.I3 - 𝒞.c)
      (fun T hT => F.main_bound hT)
  exact h4

/-- The residual entropy `s_B(0) = lim_{T ↓ 0} s_B(T)`. -/
noncomputable def s0 : ℝ := limUnder (𝓝[>] (0 : ℝ)) F.sB

/-- The zero-temperature boundary energy `e_B = lim_{T ↓ 0} F_B(T)`. -/
noncomputable def eB : ℝ := limUnder (𝓝[>] (0 : ℝ)) F.FB

/-- All conclusions of `residual_entropy` for the boundary flow, with the two limits identified
with `F.s0` and `F.eB`: the free energy `F_B` is concave (thermal g-theorem) and differentiable,
and `s_B = -F_B'` is bounded below by Eq. (3). -/
theorem lowT_residual :
    -𝒞.I3 - 𝒞.c ≤ F.s0 ∧ Tendsto F.sB (𝓝[>] 0) (𝓝 F.s0) ∧
      (∀ T, 0 < T → F.s0 ≤ F.sB T) ∧ MonotoneOn F.sB (Set.Ioi 0) ∧
      Tendsto F.FB (𝓝[>] 0) (𝓝 F.eB) ∧
      (∀ T, 0 < T → F.FB T = F.eB - ∫ t in (0 : ℝ)..T, F.sB t) ∧
      (fun T => F.FB T - (F.eB - T * F.s0)) =o[𝓝[>] 0] (fun T => T) := by
  obtain ⟨s, e, h1, h2, h3, h4, h5, h6, h7⟩ :=
    residual_entropy F.FB F.g_theorem (fun T hT => F.differentiableAt_FB hT) (-𝒞.I3 - 𝒞.c)
      (fun T hT => F.main_bound hT)
  have hs : F.s0 = s := h2.limUnder_eq
  have he : F.eB = e := h5.limUnder_eq
  rw [hs, he]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- "Since `s_B(T)` decreases upon cooling and is bounded below by Eq. (3), the residual entropy
`s_B(0) = lim_{T→0} s_B(T)` exists and is finite." -/
theorem tendsto_sB : Tendsto F.sB (𝓝[>] 0) (𝓝 F.s0) := F.lowT_residual.2.1

/-- The residual entropy obeys the bound (3). -/
theorem s0_ge : -𝒞.I3 - 𝒞.c ≤ F.s0 := F.lowT_residual.1

theorem s0_le_sB {T : ℝ} (hT : 0 < T) : F.s0 ≤ F.sB T := F.lowT_residual.2.2.1 T hT

theorem tendsto_FB : Tendsto F.FB (𝓝[>] 0) (𝓝 F.eB) := F.lowT_residual.2.2.2.2.1

/-- Eq. (18), integral form: `F_B(T) = e_B - ∫₀ᵀ s_B(t) dt`. -/
theorem eq18_integral {T : ℝ} (hT : 0 < T) :
    F.FB T = F.eB - ∫ t in (0 : ℝ)..T, F.sB t := F.lowT_residual.2.2.2.2.2.1 T hT

/-- Eq. (18): `F_B(T) = e_B - T s_B(0) + o(T)`. -/
theorem eq18 : (fun T => F.FB T - (F.eB - T * F.s0)) =o[𝓝[>] 0] (fun T => T) :=
  F.lowT_residual.2.2.2.2.2.2

/-- With the boundary energy subtracted, `log z_B(β) → s_B(0)` as `β → ∞`. -/
theorem tendsto_log_zB :
    Tendsto (fun β => Real.log (F.zB β) + β * F.eB) atTop (𝓝 F.s0) := by
  have h0 : Tendsto (fun T => (F.FB T - (F.eB - T * F.s0)) / T) (𝓝[>] 0) (𝓝 0) :=
    F.eq18.tendsto_div_nhds_zero
  have h1 : Tendsto (fun T => F.s0 - (F.FB T - (F.eB - T * F.s0)) / T) (𝓝[>] 0) (𝓝 F.s0) := by
    simpa using tendsto_const_nhds.sub h0
  have h2 : Tendsto (fun β : ℝ => F.s0 - (F.FB β⁻¹ - (F.eB - β⁻¹ * F.s0)) / β⁻¹) atTop
      (𝓝 F.s0) := h1.comp tendsto_inv_atTop_nhdsGT_zero
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hβ' : β ≠ 0 := hβ.ne'
  simp only [FB, one_div, inv_inv]
  field_simp
  ring

/-- "At an infrared conformal fixed point, `s_B(0) = log g_IR`": with the boundary energy
subtracted, the boundary partition function converges to `g_IR = e^{s_B(0)}` at low
temperature. -/
theorem tendsto_zB_mul_exp :
    Tendsto (fun β => F.zB β * Real.exp (β * F.eB)) atTop (𝓝 (Real.exp F.s0)) := by
  have h := (Real.continuous_exp.tendsto F.s0).comp F.tendsto_log_zB
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  simp only [Function.comp_apply]
  rw [Real.exp_add, Real.exp_log (F.zB_pos hβ)]

/-! ### Eq. (19): the bulk gap suppresses the nonvacuum states -/

/-- The strip partition function relative to the vacuum contribution, in the closed channel:
`Z(uβ, β) / (e^{πcu/6} z_B(β)²) = ∑ᵢ |⟨i|B_β⟩|² e^{-2πuΔᵢ} / |⟨0|B_β⟩|²`. -/
theorem lowT_Zstrip_ratio_eq {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    F.Zstrip (u * β) β / (Real.exp (π * 𝒞.c * u / 6) * F.zB β ^ 2)
      = laplaceSum (F.weight β) 𝒞.Δ (2 * π * u) / F.weight β 𝒞.vac := by
  have he : Real.exp (π * 𝒞.c * u / 6) ≠ 0 := (Real.exp_pos _).ne'
  have h1 : π * 𝒞.c * (u * β) / (6 * β) = π * 𝒞.c * u / 6 := by
    field_simp
  have h2 : u * β / β = u := by field_simp
  rw [F.eq6 (mul_pos hu hβ) hβ, h1, h2, F.norm_sq_ψt hβ hu, F.weight_vac,
    mul_div_mul_left _ _ he]

/-- "On the square strip the ratio of the nonvacuum and vacuum contributions is `a₀(1)⁻² - 1`":
`a₀(1)⁻² = ‖e^{-πD}B_β‖² / z_B(β)²` as a ratio of closed-channel Laplace sums. -/
theorem lowT_a0_inv_sq_eq {β : ℝ} (hβ : 0 < β) :
    (F.a0 β 1)⁻¹ ^ 2 = laplaceSum (F.weight β) 𝒞.Δ (2 * π) / F.weight β 𝒞.vac := by
  have h := F.norm_sq_ψt hβ one_pos
  rw [mul_one] at h
  rw [← h, F.weight_vac, a0, inv_div, div_pow]

/-- Eq. (19): on a strip of aspect ratio `u ≥ 1` the relative contribution of the nonvacuum
states is suppressed by the bulk gap,
`0 ≤ Z(L,β)/(e^{πcu/6} z_B(β)²) - 1 ≤ [a₀(1)⁻² - 1] e^{-2π(u-1)Δ₁}`. -/
theorem eq19 {β u : ℝ} (hβ : 0 < β) (hu : 1 ≤ u) :
    0 ≤ F.Zstrip (u * β) β / (Real.exp (π * 𝒞.c * u / 6) * F.zB β ^ 2) - 1 ∧
    F.Zstrip (u * β) β / (Real.exp (π * 𝒞.c * u / 6) * F.zB β ^ 2) - 1
      ≤ ((F.a0 β 1)⁻¹ ^ 2 - 1) * Real.exp (-(2 * π * (u - 1) * 𝒞.gap)) := by
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu
  have hvac : 0 < F.weight β 𝒞.vac := by
    rw [F.weight_vac]
    exact pow_pos (F.zB_pos hβ) 2
  have key := laplaceSum_gap_tail_ratio (F.weight_nonneg β)
    (fun t ht => F.summable_weight hβ ht) 𝒞.vac 𝒞.Δ_vac hvac 𝒞.gap_le
    (t₀ := 2 * π) (t := 2 * π * u) (by positivity)
    (by nlinarith [Real.pi_pos])
  have hexp : (2 * π * u - 2 * π) * 𝒞.gap = 2 * π * (u - 1) * 𝒞.gap := by ring
  rw [hexp] at key
  rw [F.lowT_Zstrip_ratio_eq hβ hu0, F.lowT_a0_inv_sq_eq hβ]
  exact key

/-- "Equation (17) bounds the prefactor uniformly in `B` and `T`." -/
theorem a0_inv_sq_le {β : ℝ} (hβ : 0 < β) :
    (F.a0 β 1)⁻¹ ^ 2 ≤ Real.exp (2 * (𝒞.I3 + 𝒞.c - π * 𝒞.c / 12)) := by
  have ha := F.a0_pos hβ one_pos
  have h17 := F.eq17 hβ
  have h1 : (F.a0 β 1)⁻¹ ^ 2 = Real.exp (2 * -Real.log (F.a0 β 1)) := by
    rw [← Real.log_inv, two_mul, Real.exp_add, Real.exp_log (inv_pos.2 ha), sq]
  rw [h1]
  exact Real.exp_le_exp.2 (by linarith)

/-- Eq. (19) in logarithmic form with the uniform prefactor: for `L ≥ β`,
`0 ≤ log Z(L,β) - πcL/(6β) - 2 log z_B(β) ≤ K e^{-2π(L/β-1)Δ₁}`,
`K = exp(2(I⁽³⁾(1/2) + c - πc/12))`. -/
theorem eq19_log {L β : ℝ} (hβ : 0 < β) (hL : β ≤ L) :
    0 ≤ Real.log (F.Zstrip L β) - π * 𝒞.c * L / (6 * β) - 2 * Real.log (F.zB β) ∧
    Real.log (F.Zstrip L β) - π * 𝒞.c * L / (6 * β) - 2 * Real.log (F.zB β)
      ≤ Real.exp (2 * (𝒞.I3 + 𝒞.c - π * 𝒞.c / 12))
          * Real.exp (-(2 * π * (L / β - 1) * 𝒞.gap)) := by
  have hL0 : 0 < L := lt_of_lt_of_le hβ hL
  have hu : 1 ≤ L / β := (one_le_div hβ).2 hL
  have hz := F.zB_pos hβ
  have hZ := F.Zstrip_pos hL0 hβ
  obtain ⟨h1, h2⟩ := F.eq19 hβ hu
  have hLβ : L / β * β = L := div_mul_cancel₀ L hβ.ne'
  rw [hLβ] at h1 h2
  set R : ℝ := F.Zstrip L β / (Real.exp (π * 𝒞.c * (L / β) / 6) * F.zB β ^ 2) with hR
  have hden : 0 < Real.exp (π * 𝒞.c * (L / β) / 6) * F.zB β ^ 2 :=
    mul_pos (Real.exp_pos _) (pow_pos hz 2)
  have hRpos : 0 < R := div_pos hZ hden
  have hlog : Real.log R
      = Real.log (F.Zstrip L β) - π * 𝒞.c * L / (6 * β) - 2 * Real.log (F.zB β) := by
    rw [hR, Real.log_div hZ.ne' hden.ne', Real.log_mul (Real.exp_pos _).ne' (pow_pos hz 2).ne',
      Real.log_exp, Real.log_pow]
    have : π * 𝒞.c * (L / β) / 6 = π * 𝒞.c * L / (6 * β) := by
      field_simp
    rw [this]
    push_cast
    ring
  rw [← hlog]
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have h3 : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos hRpos
  have h4 : ((F.a0 β 1)⁻¹ ^ 2 - 1) * Real.exp (-(2 * π * (L / β - 1) * 𝒞.gap))
      ≤ Real.exp (2 * (𝒞.I3 + 𝒞.c - π * 𝒞.c / 12))
          * Real.exp (-(2 * π * (L / β - 1) * 𝒞.gap)) :=
    mul_le_mul_of_nonneg_right (by linarith [F.a0_inv_sq_le hβ]) (Real.exp_pos _).le
  linarith

/-! ### Eq. (1): the strip entropy subtraction (Sec. S2) -/

/-- The strip partition function is the unweighted Laplace sum of the strip spectrum. -/
theorem lowT_Zstrip_eq_laplaceSum (L β : ℝ) : F.Zstrip L β = laplaceSum 1 (F.E L) β :=
  (laplaceSum_one (F.E L) β).symm

/-- The function `β ↦ log Z(L, β)` as the logarithm of a Laplace sum. -/
theorem lowT_log_Zstrip_eq (L : ℝ) :
    (fun β => Real.log (F.Zstrip L β)) = fun β => Real.log (laplaceSum 1 (F.E L) β) := by
  funext β
  rw [F.lowT_Zstrip_eq_laplaceSum]

/-- `log z_B` is differentiable at every `β > 0` ("`z_B` is differentiable at finite
temperature"). -/
theorem lowT_differentiableAt_log_zB {β : ℝ} (hβ : 0 < β) :
    DifferentiableAt ℝ (fun b => Real.log (F.zB b)) β :=
  (F.zB_differentiable β hβ).log (F.zB_pos hβ).ne'

/-- The strip entropy is `S_BB(L,T) = (1 - β∂_β) log Z(L, β)` at `β = 1/T`. -/
theorem lowT_SBB_eq {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    F.SBB L T = Real.log (F.Zstrip L (1 / T))
      - (1 / T) * deriv (fun β => Real.log (F.Zstrip L β)) (1 / T) := by
  have := F.κ_nonempty L
  rw [F.lowT_log_Zstrip_eq, F.lowT_Zstrip_eq_laplaceSum]
  exact gibbsEntropy_eq (fun β hβ => F.summable_gibbs L β hL hβ) (one_div_pos.2 hT)

/-- Sec. S2: "Thus `log Z(L,β) = πcL/(6β) + 2 log z_B(β) + O(e^{-γL})` uniformly near `β₀`, with
`γ > 0`" — here with `γ = 4πΔ₁/(3β₀)` on the neighbourhood `|β - β₀| < β₀/2`, for
`L ≥ 3β₀/2`. -/
theorem lowT_approx {β₀ : ℝ} (hβ₀ : 0 < β₀) {L β : ℝ} (hL : 3 * β₀ / 2 ≤ L)
    (hβ : |β - β₀| < β₀ / 2) :
    |Real.log (F.Zstrip L β) - π * 𝒞.c * L / (6 * β) - 2 * Real.log (F.zB β)|
      ≤ Real.exp (2 * (𝒞.I3 + 𝒞.c - π * 𝒞.c / 12)) * Real.exp (2 * π * 𝒞.gap)
          * Real.exp (-(4 * π * 𝒞.gap / (3 * β₀) * L)) := by
  have hgap := 𝒞.gap_pos
  rw [abs_lt] at hβ
  have hβpos : 0 < β := by linarith [hβ.1]
  have hβL : β ≤ L := by linarith [hβ.2]
  have hLpos : 0 < L := lt_of_lt_of_le hβpos hβL
  obtain ⟨h1, h2⟩ := F.eq19_log hβpos hβL
  rw [abs_of_nonneg h1]
  refine h2.trans ?_
  rw [mul_assoc (Real.exp (2 * (𝒞.I3 + 𝒞.c - π * 𝒞.c / 12))),
    ← Real.exp_add (2 * π * 𝒞.gap)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
  have h3 : L / (3 * β₀ / 2) ≤ L / β :=
    div_le_div_of_nonneg_left hLpos.le hβpos (by linarith [hβ.2])
  have h4 : 4 * π * 𝒞.gap / (3 * β₀) * L = 2 * π * 𝒞.gap * (L / (3 * β₀ / 2)) := by
    field_simp
    ring
  rw [h4]
  have h5 : 0 ≤ 2 * π * 𝒞.gap := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h5]

/-- **Eq. (1)** (Sec. S2): the boundary entropy is half of the strip entropy minus the bulk
entropy density, in the limit of a long strip:
`s_B(T) = ½ lim_{L→∞} [S_BB(L,T) - (πc/3) L T]`. -/
theorem eq1 {T : ℝ} (hT : 0 < T) :
    Tendsto (fun L => (1 / 2 : ℝ) * (F.SBB L T - π * 𝒞.c / 3 * L * T)) atTop (𝓝 (F.sB T)) := by
  have hβ₀ : 0 < 1 / T := one_div_pos.2 hT
  have hgap := 𝒞.gap_pos
  have key := strip_entropy_limit (fun L β => Real.log (F.Zstrip L β))
    (fun β => 2 * Real.log (F.zB β)) 𝒞.c (1 / T) hβ₀
    (fun L hL => by
      have := F.κ_nonempty L
      rw [F.lowT_log_Zstrip_eq]
      exact convexOn_log_laplaceSum DiscreteLaplace.one_weight_nonneg
        (DiscreteLaplace.one_weight_summable fun β hβ => F.summable_gibbs L β hL hβ)
        DiscreteLaplace.one_weight_pos)
    (fun L hL => by
      have := F.κ_nonempty L
      rw [F.lowT_log_Zstrip_eq]
      exact (hasDerivAt_log_laplaceSum DiscreteLaplace.one_weight_nonneg
        (DiscreteLaplace.one_weight_summable fun β hβ => F.summable_gibbs L β hL hβ)
        DiscreteLaplace.one_weight_pos hβ₀).differentiableAt)
    ((F.lowT_differentiableAt_log_zB hβ₀).const_mul 2)
    (Real.exp (2 * (𝒞.I3 + 𝒞.c - π * 𝒞.c / 12)) * Real.exp (2 * π * 𝒞.gap))
    (4 * π * 𝒞.gap / (3 * (1 / T))) (1 / T / 2) (3 * (1 / T) / 2)
    (by positivity) (by positivity)
    (fun L hL β hβ => F.lowT_approx hβ₀ hL hβ)
  have hlim : (2 * Real.log (F.zB (1 / T))
      - 1 / T * deriv (fun β => 2 * Real.log (F.zB β)) (1 / T)) = 2 * F.sB T := by
    rw [F.sB_eq hT, deriv_const_mul _ (F.lowT_differentiableAt_log_zB hβ₀)]
    ring
  have key2 := key.const_mul (1 / 2 : ℝ)
  simp only [hlim] at key2
  have hfin : (1 / 2 : ℝ) * (2 * F.sB T) = F.sB T := by ring
  rw [hfin] at key2
  refine key2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [F.lowT_SBB_eq hL hT]
  have : π * 𝒞.c / 3 * L / (1 / T) = π * 𝒞.c / 3 * L * T := by
    field_simp
  rw [this]

/-! ### Sec. S5: the boundary heat capacity vanishes -/

/-- Sec. S5 for the boundary flow, with the boundary energy subtracted ("choose the boundary
energy so that `e_B = 0`"): the function `J(β) = 2 log z_B(β) + 2 β e_B` is `C²` on `(0, ∞)` and
`β² J''(β) → 0` as `β → ∞`.  This is `heat_capacity_vanishes` applied to the shifted strip
spectrum `E_n(L) - 2 e_B`, with Eq. (19) (`eq19_log`) and Eq. (18) (`tendsto_log_zB`) as
inputs. -/
theorem lowT_heat_capacity :
    ContDiffOn ℝ 2 (fun β => 2 * Real.log (F.zB β) + 2 * β * F.eB) (Set.Ioi 0) ∧
    Tendsto (fun β => β ^ 2
      * iteratedDeriv 2 (fun β => 2 * Real.log (F.zB β) + 2 * β * F.eB) β) atTop (𝓝 0) := by
  have : ∀ L, Nonempty (F.κ L) := F.κ_nonempty
  have hshift : ∀ (L β : ℝ) (n : F.κ L), Real.exp (-(β * (F.E L n - 2 * F.eB)))
      = Real.exp (2 * β * F.eB) * Real.exp (-(β * F.E L n)) := by
    intro L β n
    rw [← Real.exp_add]
    congr 1
    ring
  refine heat_capacity_vanishes F.κ (fun L n => F.E L n - 2 * F.eB) ?_
    (fun β => 2 * Real.log (F.zB β) + 2 * β * F.eB) 𝒞.c
    (Real.exp (2 * (𝒞.I3 + 𝒞.c - π * 𝒞.c / 12))) 𝒞.gap (2 * F.s0) 𝒞.gap_pos ?_ ?_
  · intro L hL β hβ
    simp only [hshift]
    exact (F.summable_gibbs L β hL hβ).mul_left _
  · intro L β hβ hβL
    have hL : 0 < L := lt_of_lt_of_le hβ hβL
    have hZ := F.Zstrip_pos hL hβ
    have hlog : Real.log (∑' n : F.κ L, Real.exp (-(β * (F.E L n - 2 * F.eB))))
        = 2 * β * F.eB + Real.log (F.Zstrip L β) := by
      simp only [hshift]
      rw [tsum_mul_left, Real.log_mul (Real.exp_pos _).ne', Real.log_exp]
      · rfl
      · exact hZ.ne'
    have hrw : Real.log (∑' n : F.κ L, Real.exp (-(β * (F.E L n - 2 * F.eB))))
          - π * 𝒞.c * L / (6 * β) - (2 * Real.log (F.zB β) + 2 * β * F.eB)
        = Real.log (F.Zstrip L β) - π * 𝒞.c * L / (6 * β) - 2 * Real.log (F.zB β) := by
      rw [hlog]
      ring
    rw [hrw]
    exact F.eq19_log hβ hβL
  · have h := F.tendsto_log_zB.const_mul 2
    refine h.congr fun β => ?_
    ring

/-- Sec. S5: `log z_B` is twice continuously differentiable. -/
theorem contDiffOn_log_zB : ContDiffOn ℝ 2 (fun β => Real.log (F.zB β)) (Set.Ioi 0) := by
  have h := F.lowT_heat_capacity.1
  have h2 : ContDiffOn ℝ 2 (fun β : ℝ => (1 / 2 : ℝ)
      * ((2 * Real.log (F.zB β) + 2 * β * F.eB) - 2 * β * F.eB)) (Set.Ioi 0) :=
    contDiffOn_const.mul (h.sub (by fun_prop))
  refine h2.congr fun β _ => ?_
  ring

/-- Subtracting the boundary energy does not change the curvature of `log z_B`:
`∂_β² [2 log z_B(β) + 2 β e_B] = 2 ∂_β² log z_B(β)`. -/
theorem lowT_iteratedDeriv_two {β : ℝ} (hβ : 0 < β) :
    iteratedDeriv 2 (fun β => 2 * Real.log (F.zB β) + 2 * β * F.eB) β
      = 2 * iteratedDeriv 2 (fun β => Real.log (F.zB β)) β := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have h : deriv (fun β => 2 * Real.log (F.zB β) + 2 * β * F.eB)
      =ᶠ[𝓝 β] fun y => 2 * deriv (fun β => Real.log (F.zB β)) y + 2 * F.eB := by
    filter_upwards [Ioi_mem_nhds hβ] with y hy
    have h1 := (F.lowT_differentiableAt_log_zB hy).hasDerivAt.const_mul 2
    have h2 : HasDerivAt (fun β : ℝ => 2 * β * F.eB) (2 * F.eB) y := by
      simpa using ((hasDerivAt_id y).const_mul 2).mul_const F.eB
    exact (h1.add h2).deriv
  rw [h.deriv_eq, deriv_add_const, deriv_const_mul_field]

/-- The boundary entropy is differentiable, with
`∂_T s_B(T) = β³ ∂_β² log z_B(β)` at `β = 1/T`. -/
theorem lowT_hasDerivAt_sB {T : ℝ} (hT : 0 < T) :
    HasDerivAt F.sB
      ((1 / T) ^ 3 * iteratedDeriv 2 (fun β => Real.log (F.zB β)) (1 / T)) T := by
  have hβ : 0 < 1 / T := one_div_pos.2 hT
  have hC2 : ContDiffOn ℝ (1 + 1) (fun β => Real.log (F.zB β)) (Set.Ioi 0) := by
    rw [one_add_one_eq_two]
    exact F.contDiffOn_log_zB
  have hC1 : ContDiffOn ℝ 1 (deriv fun β => Real.log (F.zB β)) (Set.Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).1 hC2).2.2
  have hd1 : HasDerivAt (fun β => Real.log (F.zB β))
      (deriv (fun β => Real.log (F.zB β)) (1 / T)) (1 / T) :=
    (F.lowT_differentiableAt_log_zB hβ).hasDerivAt
  have hd2 : HasDerivAt (deriv fun β => Real.log (F.zB β))
      (iteratedDeriv 2 (fun β => Real.log (F.zB β)) (1 / T)) (1 / T) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hC1.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hβ)).hasDerivAt
  have hinv : HasDerivAt (fun T : ℝ => 1 / T) (-(T ^ 2)⁻¹) T := by
    simpa [one_div] using hasDerivAt_inv hT.ne'
  have h1 : HasDerivAt (fun T : ℝ => Real.log (F.zB (1 / T)))
      (deriv (fun β => Real.log (F.zB β)) (1 / T) * -(T ^ 2)⁻¹) T := hd1.comp T hinv
  have h2 : HasDerivAt (fun T : ℝ => deriv (fun β => Real.log (F.zB β)) (1 / T))
      (iteratedDeriv 2 (fun β => Real.log (F.zB β)) (1 / T) * -(T ^ 2)⁻¹) T := hd2.comp T hinv
  have h3 := h1.sub (hinv.mul h2)
  have h4 : HasDerivAt (fun T : ℝ => Real.log (F.zB (1 / T))
        - 1 / T * deriv (fun β => Real.log (F.zB β)) (1 / T))
      ((1 / T) ^ 3 * iteratedDeriv 2 (fun β => Real.log (F.zB β)) (1 / T)) T := by
    convert h3 using 1
    field_simp
    ring
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hT] with t ht
  exact F.sB_eq ht

/-- `C_B(T) = β² ∂_β² log z_B(β)` at `β = 1/T`. -/
theorem CB_eq {T : ℝ} (hT : 0 < T) :
    F.CB T = (1 / T) ^ 2 * iteratedDeriv 2 (fun β => Real.log (F.zB β)) (1 / T) := by
  rw [CB, (F.lowT_hasDerivAt_sB hT).deriv]
  field_simp

theorem CB_nonneg {T : ℝ} (hT : 0 < T) : 0 ≤ F.CB T :=
  mul_nonneg hT.le (Thermo.deriv_nonneg_of_monotoneOn_Ioi F.sB_monotoneOn hT)

/-- **Sec. S5**: the boundary heat capacity vanishes at low temperature,
`C_B(T) = β² ∂_β² log z_B(β) → 0` as `T ↓ 0`. -/
theorem tendsto_CB : Tendsto F.CB (𝓝[>] 0) (𝓝 0) := by
  have h := (F.lowT_heat_capacity.2.comp tendsto_inv_nhdsGT_zero).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT' : (0 : ℝ) < T := hT
  simp only [Function.comp_apply]
  rw [F.lowT_iteratedDeriv_two (inv_pos.2 hT'), F.CB_eq hT']
  simp only [one_div]
  ring

/-! ### Eq. (4) and the entropy lost in a sequence of crossovers -/

/-- **Eq. (4)**: `0 ≤ s_B(T₀) - s_B(0) = ∫₀^{T₀} C_B(T)/T dT ≤ s_B(T₀) + I⁽³⁾(1/2) + c`. -/
theorem eq4 {T0 : ℝ} (hT0 : 0 < T0) :
    0 ≤ F.sB T0 - F.s0 ∧
    IntervalIntegrable (fun T => F.CB T / T) volume 0 T0 ∧
    F.sB T0 - F.s0 = ∫ T in (0 : ℝ)..T0, F.CB T / T ∧
    F.sB T0 - F.s0 ≤ F.sB T0 + 𝒞.I3 + 𝒞.c := by
  obtain ⟨h1, h2, h3⟩ := entropy_loss_integral F.sB F.s0 T0 hT0
    (fun T hT => (F.lowT_hasDerivAt_sB hT).differentiableAt) F.sB_monotoneOn F.tendsto_sB
  exact ⟨h3, h1, h2.symm, by linarith [F.s0_ge]⟩

/-- "An infinite sequence of crossovers is therefore possible only if the entropy lost per
crossover tends to zero": along any decreasing sequence of temperatures the entropy losses are
nonnegative, summable (with total at most `s_B(T₀) + I⁽³⁾(1/2) + c`) and tend to zero. -/
theorem crossover_losses (Tseq : ℕ → ℝ) (hpos : ∀ k, 0 < Tseq k) (hanti : Antitone Tseq) :
    (∀ k, 0 ≤ F.sB (Tseq k) - F.sB (Tseq (k + 1))) ∧
    Summable (fun k => F.sB (Tseq k) - F.sB (Tseq (k + 1))) ∧
    ∑' k, (F.sB (Tseq k) - F.sB (Tseq (k + 1))) ≤ F.sB (Tseq 0) + 𝒞.I3 + 𝒞.c ∧
    Tendsto (fun k => F.sB (Tseq k) - F.sB (Tseq (k + 1))) atTop (𝓝 0) := by
  have hnn : ∀ k, 0 ≤ F.sB (Tseq k) - F.sB (Tseq (k + 1)) := fun k =>
    sub_nonneg.2 (F.sB_monotoneOn (hpos (k + 1)) (hpos k) (hanti (Nat.le_succ k)))
  have hsum : ∀ n, ∑ i ∈ Finset.range n, (F.sB (Tseq i) - F.sB (Tseq (i + 1)))
      ≤ F.sB (Tseq 0) + 𝒞.I3 + 𝒞.c := by
    intro n
    rw [Finset.sum_range_sub' (fun i => F.sB (Tseq i))]
    linarith [F.main_bound (hpos n)]
  have hS := summable_of_sum_range_le hnn hsum
  exact ⟨hnn, hS, Real.tsum_le_of_sum_range_le hnn hsum, hS.tendsto_atTop_zero⟩

/-- The boundary entropy is integrable down to zero temperature, so the integral in Eq. (18)
(`eq18_integral`) is a genuine integral: `s_B` is monotone and bounded on `(0, T]`. -/
theorem intervalIntegrable_sB {T : ℝ} (hT : 0 < T) : IntervalIntegrable F.sB volume 0 T := by
  have hmono : MonotoneOn F.sB (Set.Ioc 0 T) :=
    F.sB_monotoneOn.mono (fun x hx => hx.1)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  have hmeas : AEStronglyMeasurable F.sB (volume.restrict (Set.Ioc 0 T)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc hmono).aestronglyMeasurable
  refine IntegrableOn.of_bound (by simp) hmeas (max |F.s0| |F.sB T|) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun x hx => ?_
  have h1 := F.s0_le_sB hx.1
  have h2 := F.sB_monotoneOn (show x ∈ Set.Ioi (0:ℝ) from hx.1)
    (show T ∈ Set.Ioi (0:ℝ) from hT) hx.2
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have := neg_abs_le (F.s0)
    have := le_max_left |F.s0| |F.sB T|
    linarith
  · have := le_abs_self (F.sB T)
    have := le_max_right |F.s0| |F.sB T|
    linarith

end BoundaryFlow

end ImpurityBound

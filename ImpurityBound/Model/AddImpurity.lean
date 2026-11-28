import Mathlib
import ImpurityBound.Core.LowTemperature
import ImpurityBound.Model.Trivial

/-!
# Adding a decoupled impurity to an arbitrary boundary flow (module T2)

This file formalizes, in full generality, the sentence of the paper
*Bulk Entanglement Bounds Quantum Impurity Entropy from Below* that follows Eq. (4) (page 2):

> "The loss can be arbitrarily large in the same bulk theory, since even a decoupled impurity
> with a unique ground state can have arbitrarily many levels below `T₀`."

`ImpurityBound.Model.Trivial` proves this sentence for the *trivial* bulk theory (`c = 0`,
`H = ℂ`).  Here it is proved for **every** bulk theory `𝒞 : BulkCFT` and every boundary flow
`F : BoundaryFlow 𝒞` (every inhabitant of the hypothesis structures of
`ImpurityBound.Core.Setup`): the hypotheses on a boundary flow are stable under tensoring the
boundary with a decoupled impurity with finitely many levels, as physics demands, and doing so
adds the Gibbs entropy of the impurity to the boundary entropy.

## The construction

For a finite, nonempty level set `ε : K → ℝ`,

* `addImpurity F K ε : BoundaryFlow 𝒞` is the flow `F` with one copy of the impurity at each end
  of the strip.  The closed-channel state picks up the trace over the impurity,
  `ψt β u ↦ Z_imp(β) • ψt β u` with `Z_imp(β) = ∑ₖ e^{-βεₖ}` (`Model.impurityZ`), and the strip
  spectrum becomes `E_n(L) + ε_j + ε_k` on `(K × K) × κ L`.  All fields of `BoundaryFlow` are
  proved from those of `F`: Eq. (6) because `Tr e^{-βH}` is multiplied by `Z_imp(β)²`; the
  thermal g-theorem because the free energy `-T log Z_imp(1/T)` of an honest trace is concave
  (`freeEnergy_concaveOn`); the quantum energy inequality (11) because the pressure is unchanged
  (`Z_imp` does not depend on `L`); reflection positivity and Möbius covariance (S2) because the
  state is rescaled by a positive number.

## Statements

* `zB_addImpurity` — `z_B(β) ↦ Z_imp(β) z_B(β)`; `Zstrip_addImpurity` — `Z ↦ Z_imp² Z`;
  `FB_addImpurity` — the boundary free energies add.
* `sB_addImpurity` — Eq. (8) for the combined flow:
  `s_B(T) ↦ s_B(T) + S_imp(T)`, with `S_imp(T) = gibbsEntropy ε (1/T)` the Gibbs entropy of the
  impurity.
* `s0_addImpurity` — the residual entropy becomes `s_B(0) + log (ground-state degeneracy)`
  (`tendsto_sB_addImpurity`); in particular an impurity with a unique ground state does not
  change `s_B(0)` (`s0_addImpurity_excitedLevels`).
* `sB_sub_s0_addImpurity` — the entropy lost upon cooling is the loss of `F` plus the loss of
  the impurity.
* `SBB_addImpurity` — the strip entropy becomes `S_BB(L,T) + 2 S_imp(T)` (one impurity at each
  end), in agreement with `sB_addImpurity` and the definition (1) of `s_B`.
* `entropy_loss_unbounded_of_flow` — **the sentence after Eq. (4)**: for every flow `F` of the
  bulk theory `𝒞` and every `M` there is a flow `F'` of the *same* bulk theory and a temperature
  `T₀ > 0` with `s_B(T₀) - s_B(0) ≥ M`.  The more precise `entropy_loss_unbounded_of_flow_at`
  says that this happens at *every* fixed `T₀ > 0`, for the impurity `excitedLevels n Δ` with a
  unique ground state and `n` levels at an arbitrary excitation energy `Δ > 0` (e.g. below
  `T₀`), with `n` large; `le_sB_addImpurity_excitedLevels` is the quantitative form
  `s_B'(T) ≥ s_B(T) + log (1 + n e^{-Δ/T})`.

## Deviations from the blueprint

* `sB_addImpurity` carries the hypothesis `0 < T` (as `sB_decoupled` does), which the blueprint
  leaves implicit.  It cannot be dropped: the fields of `BoundaryFlow` constrain `ψt β u` only
  for `β > 0`, so `ψt β u = 0` for all `β < 0` is allowed; then for `T < 0` both `F_B` and the
  free energy of the combined flow vanish near `T` (`Real.log 0 = 0`), the left side and
  `F.sB T` are `0`, and the identity would say `gibbsEntropy ε (1/T) = 0`, which is false e.g.
  for two degenerate levels.
* The blueprint lists "the corresponding statement for `s0`" without a formula; it is
  `s0_addImpurity : (addImpurity F K ε).s0 = F.s0 + Real.log (groundDegeneracy ε)`.
* In the lemmas the type `K` is an implicit argument (it is determined by `ε`), as in
  `ImpurityBound.Model.Trivial`.
-/

open scoped InnerProductSpace ContDiff ComplexConjugate
open Real Filter Topology MeasureTheory

namespace ImpurityBound.Model

variable {𝒞 : BulkCFT}

/-! ### Auxiliary identities -/

section Auxiliary

variable (F : BoundaryFlow 𝒞) {K : Type} [Fintype K] (ε : K → ℝ)

/-- The vacuum amplitude of the rescaled closed-channel state `Z_imp(β) • ψt β 1`. -/
theorem addImpurity_inner_vac [Nonempty K] (b : ℝ) :
    ‖⟪𝒞.basis 𝒞.vac, ((impurityZ ε b : ℝ) : ℂ) • F.ψt b 1⟫_ℂ‖
      = impurityZ ε b * ‖⟪𝒞.basis 𝒞.vac, F.ψt b 1⟫_ℂ‖ := by
  rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (impurityZ_pos ε b)]

/-- The Boltzmann weight of the combined system factorises. -/
theorem addImpurity_exp_split (a b c β : ℝ) :
    Real.exp (-(β * (a + b + c))) = Real.exp (-(β * (a + b))) * Real.exp (-(β * c)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The Gibbs trace of the combined system is finite. -/
theorem addImpurity_summable {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    Summable (fun n : (K × K) × F.κ L =>
      Real.exp (-(β * (ε n.1.1 + ε n.1.2))) * Real.exp (-(β * F.E L n.2))) :=
  Summable.mul_of_nonneg (f := fun jk : K × K => Real.exp (-(β * (ε jk.1 + ε jk.2))))
    (g := fun n : F.κ L => Real.exp (-(β * F.E L n))) Summable.of_finite
    (F.summable_gibbs L β hL hβ) (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

/-- The strip partition function of the combined system is `Z_imp(β)²` times that of `F`. -/
theorem addImpurity_tsum {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    ∑' n : (K × K) × F.κ L, Real.exp (-(β * (ε n.1.1 + ε n.1.2 + F.E L n.2)))
      = impurityZ ε β ^ 2 * ∑' n : F.κ L, Real.exp (-(β * F.E L n)) := by
  simp only [addImpurity_exp_split]
  rw [← tsum_prod_exp ε β]
  exact (Summable.tsum_mul_tsum (f := fun jk : K × K => Real.exp (-(β * (ε jk.1 + ε jk.2))))
    (g := fun n : F.κ L => Real.exp (-(β * F.E L n))) Summable.of_finite
    (F.summable_gibbs L β hL hβ) (addImpurity_summable F ε hL hβ)).symm

end Auxiliary

/-! ### The construction -/

/-- The boundary flow `F` with a decoupled impurity with finitely many levels `ε : K → ℝ` added
at each end of the strip: the closed-channel state is multiplied by the impurity partition
function, `ψt β u ↦ Z_imp(β) • ψt β u`, and the strip spectrum is `E_n(L) + ε_j + ε_k` on
`(K × K) × κ L`.  The hypotheses of `BoundaryFlow` are stable under this operation. -/
noncomputable def addImpurity (F : BoundaryFlow 𝒞) (K : Type) [Fintype K] [Nonempty K]
    (ε : K → ℝ) : BoundaryFlow 𝒞 where
  ψt := fun β u => ((impurityZ ε β : ℝ) : ℂ) • F.ψt β u
  ψt_semigroup := by
    intro β u s hβ hu hs
    rw [F.ψt_semigroup β u s hβ hu hs, map_smul]
  κ := fun L => (K × K) × F.κ L
  κ_nonempty := fun L => by
    have := F.κ_nonempty L
    infer_instance
  E := fun L n => ε n.1.1 + ε n.1.2 + F.E L n.2
  summable_gibbs := by
    intro L β hL hβ
    simp only [addImpurity_exp_split]
    exact addImpurity_summable F ε hL hβ
  open_closed := by
    intro L β hL hβ
    rw [addImpurity_tsum F ε hL hβ, F.open_closed L β hL hβ, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (impurityZ_pos ε β)]
    ring
  zB_differentiable := by
    intro β hβ
    simp only [addImpurity_inner_vac]
    exact ((differentiable_impurityZ ε).differentiableAt).mul (F.zB_differentiable β hβ)
  g_theorem := by
    simp only [addImpurity_inner_vac]
    have h1 : ConcaveOn ℝ (Set.Ioi 0)
        (fun T : ℝ => -T * Real.log (impurityZ ε (1 / T))) := by
      have := freeEnergy_concaveOn (impurity_summable ε)
      simpa only [laplaceSum_one_fintype] using this
    have h2 := h1.add F.g_theorem
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    have key : ∀ T : ℝ, 0 < T →
        -T * Real.log (impurityZ ε (1 / T) * ‖⟪𝒞.basis 𝒞.vac, F.ψt (1 / T) 1⟫_ℂ‖)
          = (-T * Real.log (impurityZ ε (1 / T)))
            + (-T * Real.log ‖⟪𝒞.basis 𝒞.vac, F.ψt (1 / T) 1⟫_ℂ‖) := by
      intro T hT
      have hz : 0 < ‖⟪𝒞.basis 𝒞.vac, F.ψt (1 / T) 1⟫_ℂ‖ := F.zB_pos (one_div_pos.2 hT)
      rw [Real.log_mul (impurityZ_pos ε _).ne' hz.ne']
      ring
    have hz : (0 : ℝ) < a • x + b • y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
    have := h2.2 hx hy ha hb hab
    simp only [Pi.add_apply] at this
    show a • (-x * Real.log (impurityZ ε (1 / x) * ‖⟪𝒞.basis 𝒞.vac, F.ψt (1 / x) 1⟫_ℂ‖))
        + b • (-y * Real.log (impurityZ ε (1 / y) * ‖⟪𝒞.basis 𝒞.vac, F.ψt (1 / y) 1⟫_ℂ‖))
      ≤ -(a • x + b • y) * Real.log (impurityZ ε (1 / (a • x + b • y))
          * ‖⟪𝒞.basis 𝒞.vac, F.ψt (1 / (a • x + b • y)) 1⟫_ℂ‖)
    rw [key x hx, key y hy, key _ hz]
    exact this
  qei := by
    intro L β hL hβ
    obtain ⟨τp, τm, hsum, hp, hm⟩ := F.qei L β hL hβ
    refine ⟨τp, τm, ?_, hp, hm⟩
    rw [hsum]
    congr 1
    have hev : (fun L' : ℝ => Real.log (∑' n : (K × K) × F.κ L',
          Real.exp (-(β * (ε n.1.1 + ε n.1.2 + F.E L' n.2)))))
        =ᶠ[𝓝 L] fun L' => Real.log (impurityZ ε β ^ 2)
          + Real.log (∑' n : F.κ L', Real.exp (-(β * F.E L' n))) := by
      filter_upwards [lt_mem_nhds hL] with L' hL'
      have hZ : (0 : ℝ) < ∑' n : F.κ L', Real.exp (-(β * F.E L' n)) := F.Zstrip_pos hL' hβ
      rw [addImpurity_tsum F ε hL' hβ,
        Real.log_mul (pow_pos (impurityZ_pos ε β) 2).ne' hZ.ne']
    rw [hev.deriv_eq, deriv_const_add]
  rp := by
    intro β u hβ hu v
    obtain ⟨hre, him⟩ := F.rp β u hβ hu v
    rw [inner_smul_left, Complex.conj_ofReal]
    constructor
    · rw [Complex.re_ofReal_mul]
      exact mul_nonneg (impurityZ_pos ε β).le hre
    · rw [Complex.im_ofReal_mul, him, mul_zero]
  mobius := by
    intro β u hβ hu
    have h := (F.mobius β u hβ hu).mul_left (impurityZ ε β ^ 2)
    have e1 : ∀ x : 𝒞.H, ∀ i, 𝒞.Δ i * ‖⟪𝒞.basis i, ((impurityZ ε β : ℝ) : ℂ) • x⟫_ℂ‖ ^ 2
        = impurityZ ε β ^ 2 * (𝒞.Δ i * ‖⟪𝒞.basis i, x⟫_ℂ‖ ^ 2) := by
      intro x i
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp only [map_smul, e1, tsum_mul_left]
    convert h using 1
    ring

/-! ### Partition functions, free energy and entropy of the combined flow -/

section Thermodynamics

variable (F : BoundaryFlow 𝒞) {K : Type} [Fintype K] [Nonempty K] (ε : K → ℝ)

/-- The closed-channel state of the combined flow is `Z_imp(β) • ψt β u`. -/
theorem ψt_addImpurity (β u : ℝ) :
    (addImpurity F K ε).ψt β u = ((impurityZ ε β : ℝ) : ℂ) • F.ψt β u := rfl

/-- The strip spectrum of the combined flow is `E_n(L) + ε_j + ε_k`. -/
theorem E_addImpurity (L : ℝ) (n : (K × K) × F.κ L) :
    (addImpurity F K ε).E L n = ε n.1.1 + ε n.1.2 + F.E L n.2 := rfl

/-- The boundary partition function of the combined flow is the product
`z_B'(β) = Z_imp(β) z_B(β)`. -/
theorem zB_addImpurity (β : ℝ) :
    (addImpurity F K ε).zB β = impurityZ ε β * F.zB β :=
  addImpurity_inner_vac F ε β

/-- The strip partition function of the combined flow is `Z'(L, β) = Z_imp(β)² Z(L, β)`
(one impurity at each end). -/
theorem Zstrip_addImpurity {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    (addImpurity F K ε).Zstrip L β = impurityZ ε β ^ 2 * F.Zstrip L β :=
  addImpurity_tsum F ε hL hβ

/-- The boundary free energies add: `F_B'(T) = -T log Z_imp(1/T) + F_B(T)`. -/
theorem FB_addImpurity {T : ℝ} (hT : 0 < T) :
    (addImpurity F K ε).FB T = -T * Real.log (impurityZ ε (1 / T)) + F.FB T := by
  have hz : 0 < F.zB (1 / T) := F.zB_pos (one_div_pos.2 hT)
  rw [BoundaryFlow.FB, BoundaryFlow.FB, zB_addImpurity,
    Real.log_mul (impurityZ_pos ε _).ne' hz.ne']
  ring

/-- The derivative of the boundary free energy of the combined flow. -/
theorem hasDerivAt_FB_addImpurity {T : ℝ} (hT : 0 < T) :
    HasDerivAt (addImpurity F K ε).FB (-(gibbsEntropy ε (1 / T)) + deriv F.FB T) T := by
  have h1 : HasDerivAt (fun T : ℝ => -T * Real.log (laplaceSum 1 ε (1 / T)))
      (-(gibbsEntropy ε (1 / T))) T := hasDerivAt_freeEnergy (impurity_summable ε) hT
  have h2 : HasDerivAt F.FB (deriv F.FB T) T := (F.differentiableAt_FB hT).hasDerivAt
  refine (h1.add h2).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hT] with T' hT'
  rw [FB_addImpurity F ε hT', Pi.add_apply, laplaceSum_one_fintype]

/-- Eq. (8) for the combined flow: adding a decoupled impurity adds its Gibbs entropy
`S_imp(T) = gibbsEntropy ε (1/T)` to the boundary entropy,
`s_B'(T) = s_B(T) + S_imp(T)` for every `T > 0`. -/
theorem sB_addImpurity {T : ℝ} (hT : 0 < T) :
    (addImpurity F K ε).sB T = F.sB T + gibbsEntropy ε (1 / T) := by
  rw [BoundaryFlow.sB, (hasDerivAt_FB_addImpurity F ε hT).deriv, BoundaryFlow.sB]
  ring

/-- The impurity can only increase the boundary entropy: `s_B(T) ≤ s_B'(T)`. -/
theorem sB_le_sB_addImpurity {T : ℝ} (hT : 0 < T) : F.sB T ≤ (addImpurity F K ε).sB T := by
  rw [sB_addImpurity F ε hT]
  have := gibbsEntropy_nonneg (impurity_summable ε) (one_div_pos.2 hT)
  linarith

/-- Low-temperature limit of the combined flow:
`s_B'(T) → s_B(0) + log (ground-state degeneracy of the impurity)` as `T ↓ 0`. -/
theorem tendsto_sB_addImpurity :
    Tendsto (addImpurity F K ε).sB (𝓝[>] 0)
      (𝓝 (F.s0 + Real.log (groundDegeneracy ε))) := by
  have hinv : Tendsto (fun T : ℝ => 1 / T) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  refine (F.tendsto_sB.add ((tendsto_gibbsEntropy_atTop ε).comp hinv)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  exact (sB_addImpurity F ε hT).symm

/-- The residual entropy of the combined flow is the residual entropy of `F` plus the logarithm
of the ground-state degeneracy of the impurity. -/
theorem s0_addImpurity :
    (addImpurity F K ε).s0 = F.s0 + Real.log (groundDegeneracy ε) :=
  (tendsto_sB_addImpurity F ε).limUnder_eq

/-- The entropy lost upon cooling from `T` is the loss of `F` plus the loss
`S_imp(T) - log (ground-state degeneracy)` of the impurity. -/
theorem sB_sub_s0_addImpurity {T : ℝ} (hT : 0 < T) :
    (addImpurity F K ε).sB T - (addImpurity F K ε).s0
      = (F.sB T - F.s0) + (gibbsEntropy ε (1 / T) - Real.log (groundDegeneracy ε)) := by
  rw [sB_addImpurity F ε hT, s0_addImpurity]
  ring

/-- The strip entropy of the combined flow: each end contributes the Gibbs entropy of one
impurity, `S_BB'(L, T) = S_BB(L, T) + 2 S_imp(T)` — consistent with `sB_addImpurity` and the
definition (1) of the boundary entropy, `s_B = lim ½ [S_BB - (πc/3) L T]`. -/
theorem SBB_addImpurity {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    (addImpurity F K ε).SBB L T = F.SBB L T + 2 * gibbsEntropy ε (1 / T) := by
  have hβ : 0 < 1 / T := one_div_pos.2 hT
  have hZimp : ∀ b : ℝ, 0 < impurityZ ε b := impurityZ_pos ε
  have hev : (fun b : ℝ => Real.log ((addImpurity F K ε).Zstrip L b))
      =ᶠ[𝓝 (1 / T)] fun b => 2 * Real.log (laplaceSum 1 ε b) + Real.log (F.Zstrip L b) := by
    filter_upwards [lt_mem_nhds hβ] with b hb
    rw [Zstrip_addImpurity F ε hL hb, laplaceSum_one_fintype,
      Real.log_mul (pow_pos (hZimp b) 2).ne' (F.Zstrip_pos hL hb).ne', Real.log_pow]
    push_cast
    ring
  have hd1 : HasDerivAt (fun b : ℝ => Real.log (laplaceSum 1 ε b))
      (deriv (fun b : ℝ => Real.log (laplaceSum 1 ε b)) (1 / T)) (1 / T) :=
    (hasDerivAt_log_laplaceSum DiscreteLaplace.one_weight_nonneg
      (DiscreteLaplace.one_weight_summable (impurity_summable ε))
      DiscreteLaplace.one_weight_pos hβ).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (fun b : ℝ => Real.log (F.Zstrip L b))
      (deriv (fun b : ℝ => Real.log (F.Zstrip L b)) (1 / T)) (1 / T) := by
    have := F.κ_nonempty L
    rw [F.lowT_log_Zstrip_eq]
    exact (hasDerivAt_log_laplaceSum DiscreteLaplace.one_weight_nonneg
      (DiscreteLaplace.one_weight_summable fun b hb => F.summable_gibbs L b hL hb)
      DiscreteLaplace.one_weight_pos hβ).differentiableAt.hasDerivAt
  have hd : deriv (fun b : ℝ => 2 * Real.log (laplaceSum 1 ε b) + Real.log (F.Zstrip L b))
        (1 / T)
      = 2 * deriv (fun b : ℝ => Real.log (laplaceSum 1 ε b)) (1 / T)
        + deriv (fun b : ℝ => Real.log (F.Zstrip L b)) (1 / T) :=
    ((hd1.const_mul 2).add hd2).deriv
  rw [BoundaryFlow.lowT_SBB_eq _ hL hT, BoundaryFlow.lowT_SBB_eq _ hL hT,
    gibbsEntropy_eq (impurity_summable ε) hβ, hev.deriv_eq, hd, Zstrip_addImpurity F ε hL hβ,
    laplaceSum_one_fintype,
    Real.log_mul (pow_pos (hZimp _) 2).ne' (F.Zstrip_pos hL hβ).ne', Real.log_pow]
  push_cast
  ring

end Thermodynamics

/-! ### Unbounded entropy loss in any bulk theory -/

section Unbounded

variable (F : BoundaryFlow 𝒞)

/-- An impurity with a unique ground state does not change the residual entropy. -/
theorem s0_addImpurity_excitedLevels (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (addImpurity F _ (excitedLevels n Δ)).s0 = F.s0 := by
  rw [s0_addImpurity, groundDegeneracy_excitedLevels n hΔ]
  simp

/-- The Gibbs entropy of the impurity `excitedLevels n Δ` is at least `log (1 + n e^{-Δ/T})`. -/
theorem log_le_gibbsEntropy_excitedLevels (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) {T : ℝ} (hT : 0 < T) :
    Real.log (1 + n * Real.exp (-(Δ / T))) ≤ gibbsEntropy (excitedLevels n Δ) (1 / T) := by
  rw [← sB_decoupled (excitedLevels n Δ) hT]
  exact log_le_sB_excitedLevels n hΔ hT

/-- Adding the impurity `excitedLevels n Δ` (unique ground state, `n` levels at energy `Δ`)
raises the boundary entropy at temperature `T` by at least `log (1 + n e^{-Δ/T})`. -/
theorem le_sB_addImpurity_excitedLevels (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) {T : ℝ} (hT : 0 < T) :
    F.sB T + Real.log (1 + n * Real.exp (-(Δ / T)))
      ≤ (addImpurity F _ (excitedLevels n Δ)).sB T := by
  rw [sB_addImpurity F _ hT]
  have := log_le_gibbsEntropy_excitedLevels n hΔ hT
  linarith

/-- For *every* boundary flow `F`, every fixed temperature `T₀ > 0` and every excitation energy
`Δ > 0` (e.g. `Δ < T₀`), the entropy lost upon cooling from `T₀` by `F` with the decoupled
impurity `excitedLevels n Δ` (unique ground state, `n` levels at energy `Δ`) is unbounded in
`n`. -/
theorem entropy_loss_unbounded_of_flow_at {T₀ : ℝ} (hT₀ : 0 < T₀) {Δ : ℝ} (hΔ : 0 < Δ)
    (M : ℝ) :
    ∃ n : ℕ, M ≤ (addImpurity F _ (excitedLevels n Δ)).sB T₀
      - (addImpurity F _ (excitedLevels n Δ)).s0 := by
  obtain ⟨n, hn⟩ := entropy_loss_unbounded_at hT₀ hΔ M
  refine ⟨n, ?_⟩
  rw [sB_decoupled _ hT₀, s0_excitedLevels n hΔ, sub_zero] at hn
  rw [sB_addImpurity F _ hT₀, s0_addImpurity_excitedLevels F n hΔ]
  have := F.s0_le_sB hT₀
  linarith

/-- **"The loss can be arbitrarily large in the same bulk theory, since even a decoupled impurity
with a unique ground state can have arbitrarily many levels below `T₀`"** (the sentence after
Eq. (4)), for an arbitrary bulk theory: given any boundary flow `F` of `𝒞`, for every `M` there
is a boundary flow `F'` of the same bulk theory `𝒞` (namely `F` with a decoupled impurity added)
and a temperature `T₀ > 0` such that the entropy lost upon cooling from `T₀` is at least `M`.
See `entropy_loss_unbounded_of_flow_at` for the version at every fixed `T₀`. -/
theorem entropy_loss_unbounded_of_flow (F : BoundaryFlow 𝒞) :
    ∀ M : ℝ, ∃ F' : BoundaryFlow 𝒞, ∃ T₀ > 0, M ≤ F'.sB T₀ - F'.s0 := by
  intro M
  obtain ⟨n, hn⟩ := entropy_loss_unbounded_of_flow_at F one_pos one_pos M
  exact ⟨addImpurity F _ (excitedLevels n 1), 1, one_pos, hn⟩

end Unbounded

end ImpurityBound.Model

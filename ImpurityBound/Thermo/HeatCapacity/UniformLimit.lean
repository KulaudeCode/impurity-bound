import Mathlib
import ImpurityBound.Analysis.CenteredDifference

/-!
# Uniform limits of second derivatives (Sec. S5, "the uniform limit of `J_m''`")

This file contains the soft-analysis step of Sec. S5 ("Vanishing of the boundary heat capacity")
of the paper *Bulk Entanglement Bounds Quantum Impurity Entropy from Below*:

> "The resulting bound on `|J_{m+1}'' - J_m''|` is `O(m³ e^{-δm/3})`, summable uniformly in `w`
> and in all sufficiently large `β₀`.  Since `J_m → J`, integration against a smooth test function
> identifies the uniform limit of `J_m''` with `J''`.  Summing the tail gives
> `|J'' - J_m''| = O(m³ e^{-δm/3})`."

The abstract statement is `ImpurityBound.HeatCapacity.contDiffOn_two_of_summable_increments`:
if `F n → f` uniformly on an open interval `(a, b)`, every `F n` is `C²` there, and the
increments of the second derivatives are bounded on `(a, b)` by a summable sequence `d`, then `f`
is `C²` on `(a, b)` and `|f'' - (F n)''| ≤ ∑_{k ≥ n} d k` there.

Instead of "integration against a smooth test function" (distributional derivatives) we use the
equivalent classical route: the first derivatives `(F n)'` converge locally uniformly by the
first-order centered difference inequality (`centered_difference_bound_deriv_sub` of module M05),
and uniform limits commute with derivatives (`hasDerivAt_of_tendstoUniformlyOn`).  The conclusion
is the same as in the paper.
-/

open Set Filter Topology
open scoped ContDiff

namespace ImpurityBound

namespace HeatCapacity

/-- The second iterated derivative is the derivative of the derivative. -/
theorem iteratedDeriv_two_eq (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- **Uniform limit of second derivatives** (Sec. S5).  Let `F n` be `C²` on the open interval
`(a, b)`, let `F n → f` uniformly on `(a, b)` (`|F n - f| ≤ A n → 0`) and let the increments of
the second derivatives be bounded by a summable sequence, `|(F (n+1))'' - (F n)''| ≤ d n` on
`(a, b)`.  Then `f` is `C²` on `(a, b)`, and the second derivatives converge uniformly to `f''`
with the tail bound `|f'' - (F n)''| ≤ ∑_{k ≥ n} d k`. -/
theorem contDiffOn_two_of_summable_increments {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    {A d : ℕ → ℝ} (hF : ∀ n, ContDiffOn ℝ 2 (F n) (Ioo a b))
    (hA : ∀ n, ∀ x ∈ Ioo a b, |F n x - f x| ≤ A n) (hA0 : Tendsto A atTop (𝓝 0))
    (hd : ∀ n, ∀ x ∈ Ioo a b,
      |iteratedDeriv 2 (F (n + 1)) x - iteratedDeriv 2 (F n) x| ≤ d n)
    (hds : Summable d) :
    ContDiffOn ℝ 2 f (Ioo a b) ∧
      ∀ x ∈ Ioo a b, ∀ n, |iteratedDeriv 2 f x - iteratedDeriv 2 (F n) x| ≤ ∑' k, d (n + k) := by
  have hUo : IsOpen (Ioo a b) := isOpen_Ioo
  -- pointwise facts about the approximants
  have hFat : ∀ n, ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 (F n) x := fun n x hx =>
    (hF n).contDiffAt (hUo.mem_nhds hx)
  have hF1 : ∀ n, ∀ x ∈ Ioo a b, HasDerivAt (F n) (deriv (F n) x) x := fun n x hx =>
    ((hFat n x hx).differentiableAt (by norm_num)).hasDerivAt
  have hF2 : ∀ n, ∀ x ∈ Ioo a b, HasDerivAt (deriv (F n)) (iteratedDeriv 2 (F n) x) x := by
    intro n x hx
    rw [iteratedDeriv_two_eq]
    have h1 : ContDiffOn ℝ 1 (deriv (F n)) (Ioo a b) :=
      (hF n).deriv_of_isOpen hUo (by norm_num)
    exact ((h1.contDiffAt (hUo.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  have hptw : ∀ y ∈ Ioo a b, Tendsto (fun n => F n y) atTop (𝓝 (f y)) := by
    intro y hy
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hA0
    rw [Real.dist_eq]
    exact hA n y hy
  -- the tails of the summable sequence
  have hT0 : Tendsto (fun n => ∑' k, d (n + k)) atTop (𝓝 0) := by
    have h := tendsto_sum_nat_add d
    simpa only [add_comm] using h
  -- the second derivatives converge uniformly
  have hdd : ∀ x ∈ Ioo a b, ∀ n,
      dist (iteratedDeriv 2 (F n) x) (iteratedDeriv 2 (F n.succ) x) ≤ d n := by
    intro x hx n
    rw [dist_comm, Real.dist_eq]
    exact hd n x hx
  have hcau2 : ∀ x ∈ Ioo a b, CauchySeq (fun n => iteratedDeriv 2 (F n) x) := fun x hx =>
    cauchySeq_of_dist_le_of_summable d (hdd x hx) hds
  obtain ⟨G₂, hG₂⟩ : ∃ G₂ : ℝ → ℝ, G₂ = fun x => limUnder atTop (fun n => iteratedDeriv 2 (F n) x) :=
    ⟨_, rfl⟩
  have hlim2 : ∀ x ∈ Ioo a b, Tendsto (fun n => iteratedDeriv 2 (F n) x) atTop (𝓝 (G₂ x)) := by
    intro x hx
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcau2 x hx)
    rw [hG₂]
    simpa only [hl.limUnder_eq] using hl
  have hdist2 : ∀ x ∈ Ioo a b, ∀ n, |G₂ x - iteratedDeriv 2 (F n) x| ≤ ∑' k, d (n + k) := by
    intro x hx n
    have h := dist_le_tsum_of_dist_le_of_tendsto d (hdd x hx) hds (hlim2 x hx) n
    rwa [dist_comm, Real.dist_eq] at h
  have hunif2 : TendstoUniformlyOn (fun n => iteratedDeriv 2 (F n)) G₂ atTop (Ioo a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.1 hT0).2 ε hε] with n hn x hx
    rw [Real.dist_eq]
    exact (hdist2 x hx n).trans_lt hn
  -- the first derivatives are uniformly Cauchy on `(a + h, b - h)`: first-order centered difference
  have hsub : ∀ h, 0 < h → ∀ x ∈ Ioo (a + h) (b - h), Icc (x - h) (x + h) ⊆ Ioo a b := by
    intro h hh x hx y hy
    exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hbd1 : ∀ h, 0 < h → ∀ x ∈ Ioo (a + h) (b - h), ∀ n k,
      |deriv (F n) x - deriv (F k) x| ≤
        (A n + A k) / h + h * ((∑' j, d (n + j)) + ∑' j, d (k + j)) / 2 := by
    intro h hh x hx n k
    have hs := hsub h hh x hx
    refine centered_difference_bound_deriv_sub hh ((hF n).mono hs) ((hF k).mono hs) ?_ ?_
    · intro t ht
      have h1 := hA n t (hs ht)
      have h2 := hA k t (hs ht)
      calc |F n t - F k t| = |(F n t - f t) - (F k t - f t)| := by ring_nf
        _ ≤ |F n t - f t| + |F k t - f t| := abs_sub _ _
        _ ≤ A n + A k := add_le_add h1 h2
    · intro t ht
      have ht' := hs (Ioo_subset_Icc_self ht)
      have h1 := hdist2 t ht' n
      have h2 := hdist2 t ht' k
      calc |iteratedDeriv 2 (F n) t - iteratedDeriv 2 (F k) t|
          = |(G₂ t - iteratedDeriv 2 (F k) t) - (G₂ t - iteratedDeriv 2 (F n) t)| := by ring_nf
        _ ≤ |G₂ t - iteratedDeriv 2 (F k) t| + |G₂ t - iteratedDeriv 2 (F n) t| := abs_sub _ _
        _ ≤ (∑' j, d (n + j)) + ∑' j, d (k + j) := by linarith
  have hcau1 : ∀ h, 0 < h →
      UniformCauchySeqOn (fun n => deriv (F n)) atTop (Ioo (a + h) (b - h)) := by
    intro h hh
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have he : Tendsto (fun n => A n / h + h * (∑' j, d (n + j)) / 2) atTop (𝓝 0) := by
      have h0 := (hA0.div_const h).add ((hT0.const_mul h).div_const 2)
      simpa using h0
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 he).2 (ε / 2) (by positivity))
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rw [Real.dist_eq]
    have h0 := hbd1 h hh x hx m n
    have h1 := hN m hm
    have h2 := hN n hn
    calc |deriv (F m) x - deriv (F n) x|
        ≤ (A m + A n) / h + h * ((∑' j, d (m + j)) + ∑' j, d (n + j)) / 2 := h0
      _ = (A m / h + h * (∑' j, d (m + j)) / 2) + (A n / h + h * (∑' j, d (n + j)) / 2) := by ring
      _ < ε := by linarith
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : ℝ → ℝ, G₁ = fun x => limUnder atTop (fun n => deriv (F n) x) :=
    ⟨_, rfl⟩
  have hlim1 : ∀ h, 0 < h → ∀ x ∈ Ioo (a + h) (b - h),
      Tendsto (fun n => deriv (F n) x) atTop (𝓝 (G₁ x)) := by
    intro h hh x hx
    have hc : CauchySeq (fun n => deriv (F n) x) := (hcau1 h hh).cauchy_map hx
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
    rw [hG₁]
    simpa only [hl.limUnder_eq] using hl
  have hunif1 : ∀ h, 0 < h →
      TendstoUniformlyOn (fun n => deriv (F n)) G₁ atTop (Ioo (a + h) (b - h)) :=
    fun h hh => (hcau1 h hh).tendstoUniformlyOn_of_tendsto (hlim1 h hh)
  have hex : ∀ x ∈ Ioo a b, ∃ h, 0 < h ∧ x ∈ Ioo (a + h) (b - h) := by
    intro x hx
    have hm : 0 < min (x - a) (b - x) := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
    have h1 := min_le_left (x - a) (b - x)
    have h2 := min_le_right (x - a) (b - x)
    exact ⟨min (x - a) (b - x) / 2, by positivity, by linarith, by linarith⟩
  -- uniform limits commute with derivatives
  have hfder : ∀ x ∈ Ioo a b, HasDerivAt f (G₁ x) x := by
    intro x hx
    obtain ⟨h, hh, hxh⟩ := hex x hx
    have hVU : Ioo (a + h) (b - h) ⊆ Ioo a b := fun y hy =>
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hunif1 h hh)
      (Eventually.of_forall fun n y hy => hF1 n y (hVU hy)) (fun y hy => hptw y (hVU hy)) hxh
  have hG1der : ∀ x ∈ Ioo a b, HasDerivAt G₁ (G₂ x) x := by
    intro x hx
    refine hasDerivAt_of_tendstoUniformlyOn hUo hunif2
      (Eventually.of_forall fun n y hy => hF2 n y hy) (fun y hy => ?_) hx
    obtain ⟨h, hh, hyh⟩ := hex y hy
    exact hlim1 h hh y hyh
  have hG2c : ContinuousOn G₂ (Ioo a b) :=
    hunif2.continuousOn (Frequently.of_forall fun n =>
      continuousOn_iteratedDeriv_of_isOpen hUo (hF n) (by norm_num))
  have hderiv_f : ∀ x ∈ Ioo a b, deriv f x = G₁ x := fun x hx => (hfder x hx).deriv
  have hderiv_G1 : ∀ x ∈ Ioo a b, deriv G₁ x = G₂ x := fun x hx => (hG1der x hx).deriv
  have hcd : ContDiffOn ℝ 2 f (Ioo a b) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hUo]
    refine ⟨fun x hx => (hfder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h1 : ContDiffOn ℝ 1 G₁ (Ioo a b) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hUo]
      refine ⟨fun x hx => (hG1der x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hG2c.congr hderiv_G1
    exact h1.congr hderiv_f
  refine ⟨hcd, fun x hx n => ?_⟩
  have h2 : iteratedDeriv 2 f x = G₂ x := by
    rw [iteratedDeriv_two_eq, ← hderiv_G1 x hx]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hUo.mem_nhds hx] with y hy using hderiv_f y hy
  rw [h2]
  exact hdist2 x hx n

end HeatCapacity

end ImpurityBound

module

public import Hilbert16.Interior.RootMargin
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section

/-!
# Finite holomorphic implicit root charts (§12.7)

The graph is valid on an open inner box. Both analyticity
and the derivative margin hold on the larger closed box.
-/

noncomputable section
open Filter Set Function Metric
open scoped Topology
namespace Hilbert16.Interior.Scalar

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {f : P × ℂ → ℂ} {δ : ℝ}

structure RootPatch (f : P × ℂ → ℂ) (δ : ℝ) where
  center : P × ℂ
  radius : ℝ
  positive : 0 < radius
  root : P → ℂ
  analytic : AnalyticOnNhd ℂ root (closedBall center.1 radius)
  cert : ∀ p ∈ closedBall center.1 radius, f (p,root p) = 0 ∧ δ ≤ ‖jet f 1 (p,root p)‖
  formula : AnalyticOnNhd ℂ f (closedBall center radius)
  graph : ∀ z ∈ closedBall center radius, f z = 0 ↔ root z.1 = z.2

def RootPatch.inside (R : RootPatch f δ) := ball R.center (R.radius/2)

theorem local_patch {p : P} {x : ℂ} (ha : AnalyticAt ℂ f (p,x)) (hz : f (p,x) = 0)
    (hd : 0 < δ) (hδ : δ < ‖jet f 1 (p,x)‖) : ∃ R : RootPatch f δ, (p,x) ∈ R.inside := by
  have := FiniteDimensional.complete ℂ P
  have hn : deriv (fun y => f (p,y)) x ≠ 0 := by
    simpa only [jet,iteratedDeriv_one] using norm_pos_iff.mp (hd.trans hδ)
  have hi : ((fderiv ℂ f (p,x)).comp (ContinuousLinearMap.inr ℂ P ℂ)).IsInvertible := by
    have h := (ha.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv
    rw [← h]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hn),by
      ext
      change (1:ℂ) * deriv (fun y => f (p,y)) x = _
      rw [one_mul]
      rfl⟩
  have hc : ContDiffAt ℂ ⊤ f (p,x) := ha.contDiffAt
  let g := hc.implicitFunction top_ne_bot hi
  have hg : AnalyticAt ℂ g p := (hc.contDiffAt_implicitFunction top_ne_bot hi).analyticAt
  have he : g p = x := hc.implicitFunction_apply_self top_ne_bot hi
  have h₀ : ∀ᶠ u in 𝓝 p, f (u,g u) = 0 := by
    simpa only [hz] using hc.eventually_apply_implicitFunction top_ne_bot hi
  have h₁ : ∀ᶠ u in 𝓝 p, δ < ‖jet f 1 (u,g u)‖ := by
    have ht : Tendsto (fun u => (u,g u)) (𝓝 p) (𝓝 (p,x)) := by
      rw [← he]
      exact continuousAt_id.prodMk hg.continuousAt
    exact ht.eventually (continuousAt_const.eventually_lt (jet_analytic 1 ha).continuousAt.norm hδ)
  have h₂ : ∀ᶠ z in 𝓝 (p,x), f z = 0 ↔ g z.1 = z.2 := by
    simpa only [hz] using hc.eventually_apply_eq_iff_implicitFunction top_ne_bot hi
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hg.eventually_analyticAt.and (h₀.and h₁))
  obtain ⟨s,hs,hb'⟩ := nhds_basis_closedBall.mem_iff.mp (ha.eventually_analyticAt.and h₂)
  let R : RootPatch f δ := ⟨(p,x),min r s,lt_min hr hs,g,
    fun _ h => (hb (closedBall_subset_closedBall (min_le_left ..) h)).1,
    fun _ h => let he := (hb (closedBall_subset_closedBall (min_le_left ..) h)).2
      ⟨he.1,he.2.le⟩,
    fun _ h => (hb' (closedBall_subset_closedBall (min_le_right ..) h)).1,
    fun _ h => (hb' (closedBall_subset_closedBall (min_le_right ..) h)).2⟩
  exact ⟨R,mem_ball_self (half_pos R.positive)⟩

theorem finite_patches {K : Set (P × ℂ)} (hk : IsCompact K) (ha : AnalyticOnNhd ℂ f K)
    (hd : 0 < δ) : ∃ S : Finset (RootPatch f (δ/2)), ∀ z ∈ K, f z = 0 → δ ≤ ‖jet f 1 z‖ →
      ∃ R ∈ S, z ∈ R.inside := by
  classical
  let T := K ∩ (fun z => (f z,‖jet f 1 z‖)) ⁻¹' ({0} ×ˢ Ici δ)
  have ht : IsCompact T := by
    apply hk.of_isClosed_subset _ inter_subset_left
    have hc : ContinuousOn (fun z => (f z,‖jet f 1 z‖)) K := fun z hz =>
      ((ha _ hz).continuousAt.prodMk (jet_analytic 1 (ha _ hz)).continuousAt.norm).continuousWithinAt
    exact hc.preimage_isClosed_of_isClosed hk.isClosed (isClosed_singleton.prod isClosed_Ici)
  have he : T ⊆ ⋃ R : RootPatch f (δ/2), R.inside := by
    rintro ⟨p,x⟩ ⟨hk,h₀,hδ⟩
    obtain ⟨R,hR⟩ := local_patch (ha _ hk) h₀ (half_pos hd) ((half_lt_self hd).trans_le hδ)
    exact mem_iUnion_of_mem R hR
  obtain ⟨S,hS⟩ := ht.elim_finite_subcover RootPatch.inside (fun _ => isOpen_ball) he
  refine ⟨S,fun z hz h h' => ?_⟩
  obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (hS ⟨hz,h,h'⟩)
  exact ⟨i,hi,hz⟩

theorem separated_patches (m : ℕ) {H r : ℝ} (hH : 1 ≤ H) (hr : 0 < r) :
    ∃ δ > 0, ∃ S : Finset (RootPatch (fun z : Coeff m × ℂ => poly z.1 z.2) δ),
    ∀ (a : Coeff m) (x : ℂ), ‖a‖ = 1 → ‖x‖ ≤ H → poly a x = 0 →
      (∀ z, deriv (poly a) z = 0 → r ≤ ‖x-z‖) → ∃ R ∈ S, (a,x) ∈ R.inside := by
  let D := 2*H*(1+2*H/r)^m
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨S,hS⟩ := finite_patches ((isCompact_sphere (0 : Coeff m) 1).prod (isCompact_closedBall (0:ℂ) H))
    (fun z _ => analytic_poly z) (inv_pos.mpr hd)
  refine ⟨D⁻¹/2,by positivity,S,fun a x ha hx h₀ hs => hS (a,x)
    ⟨mem_sphere_zero_iff_norm.mpr ha,mem_closedBall_zero_iff.mpr hx⟩ h₀ ?_⟩
  have h := root_margin hH hr hx h₀ hs
  rw [ha] at h
  simp only [jet,iteratedDeriv_one]
  exact (inv_le_iff_one_le_mul₀' hd).mpr h

end Hilbert16.Interior.Scalar

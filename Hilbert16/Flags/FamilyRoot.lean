module

public import Hilbert16.Flags.FamilyDisc
public import Hilbert16.Flags.LocalFamily

@[expose] public section

/-! Holomorphic branches of a regular scalar constraint on a common transfer chart. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : ℂ} {D : Tree n (Y × ℂ) (n+1)}

omit [NormedSpace ℂ Y] [NormedSpace ℝ Y] in
lemma near_disc {J : Set (Y × ℂ)} (hj : J ∈ 𝓝 (y,b)) :
    ∃ R > 0, ∀ t ∈ closedBall b R, J ∈ 𝓝 (y,t) := by
  have ht : ∀ᶠ t in 𝓝 b, (y,t) ∈ interior J :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (interior_mem_nhds.mpr hj)
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨d/2,half_pos hd,fun _ ht => mem_interior_iff_mem_nhds.mp (h (closedBall_subset_ball (half_lt_self hd) ht))⟩

lemma LocalFamily.disc (h : L.LocalFamily (fun i => bg i ∘ Prod.fst) (y,b) D) :
    ∃ R > 0, (∀ᶠ x in L.ambient bg y, AnalyticOnNhd ℂ (fiber D x) (closedBall b R)) ∧
      ∀ᶠ u in 𝓝 y, AnalyticOnNhd ℂ (baseFiber D u) (closedBall b R) := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨R,hR,ht⟩ := near_disc hj
  refine ⟨R,hR,h.analytic_fiber ht,?_⟩
  have he := uniform (closedBall b R) (P := fun u t => (u,t) ∈ J) ht
  filter_upwards [he] with u hu t ht
  exact (h.analytic_center _ (hu _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

structure ImplicitBranch (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : Y) (b : ℂ)
    (D : Tree n (Y × ℂ) (n+1)) where
  value : Point n Y → ℂ
  center : Y → ℂ
  radius : ℝ
  pos : 0 < radius
  analytic : AnalyticAt ℂ center y
  base : center y = b
  limit : Tendsto value (L.ambient bg y) (𝓝 b)
  solves : ∀ᶠ w in L.ambient bg y, Simple b radius (fiber D w) (value w)
  central : ∀ᶠ u in 𝓝 y, Simple b radius (baseFiber D u) (center u)

theorem LocalFamily.implicit_branch (h : L.LocalFamily (fun i => bg i ∘ Prod.fst) (y,b) D)
    (hz : D.centerValue (y,b) = 0) (hd : deriv (baseFiber D y) b ≠ 0) :
    Nonempty (L.ImplicitBranch bg y b D) := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨R,hR,ht⟩ := near_disc hj
  have hs : ∀ t ∈ sphere b R, J ∈ 𝓝 (y,t) := fun _ hu => ht _ (sphere_subset_closedBall hu)
  obtain ⟨Q⟩ := solver (h.analytic_baseFiber ht) hz hd hR
  let v := fun w => pool (sphere b R) (fiber D w)
  let c := fun u => pool (sphere b R) (baseFiber D u)
  have hv : Tendsto v (L.ambient bg y) (𝓝 (c y)) := h.fiber_limit hs
  have hc : AnalyticAt ℂ c y := analytic (sphere b R) (fun t ht => h.analytic_center _ (mem_of_mem_nhds (hs _ ht)))
  refine ⟨⟨Q.v ∘ v,Q.v ∘ c,Q.r,Q.pos,Q.analytic.comp_of_eq hc rfl,Q.value,?_,?_,?_⟩⟩
  · have hh := Q.analytic.continuousAt.tendsto.comp hv
    rw [Q.value] at hh
    exact hh
  · filter_upwards [h.analytic_fiber ht,hv.eventually Q.solves] with x hx hs
    exact hs _ hx rfl
  have he := uniform (closedBall b R) (P := fun u t => (u,t) ∈ J) ht
  filter_upwards [he,hc.continuousAt.tendsto.eventually Q.solves] with u hu hs
  exact hs _ (fun t ht => (h.analytic_center _ (hu _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) rfl

namespace ImplicitBranch
omit [NormedSpace ℝ Y]
variable (v : L.ImplicitBranch bg y b D) {r : ℝ}

lemma shrink (hr : 0 < r) (hl : r ≤ v.radius) :
    (∀ᶠ w in L.ambient bg y, Simple b r (fiber D w) (v.value w)) ∧
      ∀ᶠ u in 𝓝 y, Simple b r (baseFiber D u) (v.center u) := by
  have he {F : ℂ → ℂ} {a : ℂ} (ha : Simple b v.radius F a) (ht : a ∈ ball b r) : Simple b r F a :=
    ⟨ht,ha.analytic.mono (closedBall_subset_closedBall hl),ha.zero,ha.simple,
      fun _ ht => ha.unique _ (closedBall_subset_closedBall hl ht)⟩
  have hc : Tendsto v.center (𝓝 y) (𝓝 b) := by
    have ht := v.analytic.continuousAt.tendsto
    rw [v.base] at ht
    exact ht
  exact ⟨(v.solves.and (v.limit.eventually (ball_mem_nhds _ hr))).mono (fun _ h => he h.1 h.2),
    (v.central.and (hc.eventually (ball_mem_nhds _ hr))).mono (fun _ h => he h.1 h.2)⟩

lemma uniqueness : ∀ᶠ x in (L.ambient bg y) ×ˢ 𝓝 b,
    fiber D x.1 x.2 = 0 ↔ v.value x.1 = x.2 := by
  filter_upwards [tendsto_fst.eventually v.solves,tendsto_snd.eventually (ball_mem_nhds b v.pos)] with x hv ht
  exact ⟨fun hz => (hv.unique _ (ball_subset_closedBall ht) hz).symm,fun h => h ▸ hv.zero⟩

end ImplicitBranch
end Hilbert16.Flags.Layout



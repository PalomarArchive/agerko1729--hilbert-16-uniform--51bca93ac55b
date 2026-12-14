module

public import Hilbert16.Flags.CoreSolve
public import Hilbert16.Flags.PhysicalLower

@[expose] public section

/-! Real probe neighborhoods meet every fixed stage and every central core. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α X Y : Type} (C : System α) [TopologicalSpace X] [LocallyCompactSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ξ : X → Y} {bg : Fin (C.n+1) → Y → ℂ}
  {z : C.box.Y} {y : X} {J : Set X} (hj : J ∈ 𝓝 y) (hc : ContinuousOn ξ J)
include hj hc

theorem pinned_interior : Tendsto (C.sensed ξ) (C.pinned ξ bg z y) (C.M.interiorFilter bg (ξ y)) := by
  rintro s ⟨K,hK,d,hA⟩
  let W := J ∩ ξ ⁻¹' K
  have hw : W ∈ 𝓝 y := inter_mem hj ((hc.continuousAt hj).tendsto hK)
  have he : ξ '' W ⊆ K := image_subset_iff.mpr inter_subset_right
  change ∀ᶠ w in C.pinned ξ bg z y, C.sensed ξ w ∈ s
  rw [pinned_eq,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨A,hA,B,T,K,hi,_,heq,hs,_⟩ := (hA.and (C.pin_probe hw (hc.mono inter_subset_left) m hm d)).exists
  apply le_principal_iff.mpr
  filter_upwards [heq,T.every.mp (hA T (hi.mono he))] with w heq ha
  change C.sensed ξ (w.1.2,w.2) ∈ s
  rw [← heq]
  have hb := (T.back d w).le.trans (hs w)
  exact ha 0 (((T.D w).core_iff ⟨one_pos,le_rfl⟩).mpr ⟨(T.D w).ray_sector _ hb,(T.D w).ray_margin _ hb⟩) (hs w)


end Hilbert16.Insertion.System

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} {G : StateGraph D B}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ} {τ : B.X × B.Y → B.Y} (h : G.Probe ξ bg τ)
include h

theorem Probe.interior_local : ∀ᶠ y in 𝓝 B.b,
    Tendsto (G.pointAt ξ τ) ((B.free ×ˢ 𝓝 y).bind 𝓝) (D.M.interiorFilter bg (ξ y)) := by
  filter_upwards [h.local_pin,h.analytic.eventually_analyticAt] with y hp ha
  intro s hs
  exact hp fun z => (D.pinned_interior (z := z) (bg := bg) ha.eventually_analyticAt
    (fun _ hx => hx.continuousAt.continuousWithinAt)).eventually hs

theorem Probe.interior : Tendsto (G.pointAt ξ τ) B.nearby (D.M.interiorFilter bg (ξ B.b)) :=
  h.interior_local.self_of_nhds

lemma Probe.core_limit {F : Point D.n Y → ℂ} {g : Y → ℂ} {K : B.Scalar} (hf : D.M.CoreValue bg (ξ B.b) F g)
    (he : F ∘ G.pointAt ξ τ =ᶠ[B.nearby] Complex.ofReal ∘ K) :
    B.Converges K (Complex.re ∘ g ∘ ξ) := by
  filter_upwards [h.interior_local,h.analytic.continuousAt.tendsto.eventually hf,
    Box.ordinary_near (he.filter_mono B.ranges_le_nearby)] with y hy ha he
  have hl : B.free ×ˢ 𝓝 y ≤ (B.free ×ˢ 𝓝 y).bind 𝓝 :=
    fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds
  exact Complex.continuous_re.continuousAt.tendsto.comp (((ha.2.2.comp hy).mono_left hl).congr' he)

theorem Probe.core_select {F : Point D.n (Y × ℂ) → ℂ} {g : Y × ℂ → ℂ} {u : B.X × B.Y → ℂ} {b : ℂ}
    (s : D.M.CoreSolution bg (ξ B.b) b F g) (hu : Tendsto u B.nearby (𝓝 b))
    (hz : ∀ᶠ w in B.nearby, F (append (G.pointAt ξ τ w,u w)) = 0) :
    s.value ∘ G.pointAt ξ τ =ᶠ[B.nearby] u := by
  filter_upwards [(h.interior.prodMk hu).eventually s.unique,hz] with x hx hz
  exact hx.mp hz

end Hilbert16.Insertion.StateGraph


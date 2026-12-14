module

public import Hilbert16.Flags.Segment.Aggregate
public import Hilbert16.Flags.NearTree

@[expose] public section

/-! Restrict the original moving tests to the two transition
filters on receding samples. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n r : ℕ} {L : Layout f l n}
  {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)} {side : Bool}
  {S : Support} {F : Point n (ι→ℂ) → ℂ} {G : ℝ → Point n (ι→ℂ) → ℂ}
  {D : Tree n (ι→ℂ) (r+1)} {J : Set (ι→ℂ)}
local notation "ℬ" => L.sampleBorder y bg i side
variable {hq : r+1 ≤ n+1}

variable [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (Complexify.lift y))
  (hs : ∀ᶠ z in 𝓝 (Complexify.lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
include hg hs

theorem NearTree.border (hD : L.NearTree bg J D hq) (hJ : J ∈ 𝓝 (Complexify.lift y)) :
    Support.Transitions (L.sampleBorder y bg (top hq) false) (height (top hq)) D.root D.support (sidePiece (top hq) D) := by
  apply AllEdges.aggregate hg hs
  intro β m _ d B C p P Q h ht hp u
  obtain ⟨k,hk⟩ := hD.fits
  obtain ⟨M,hM⟩ := L.exists_fixed
  obtain ⟨A,hA,hA'⟩ := (hk.and (eventually_ge_atTop M)).exists
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA' hJ k hp
  have hh := (hA T.family T.inputs).2.2 u
  rw [T.family.narrow_delay,Nat.add_zero,← Moving.sideTail_eq] at hh
  obtain ⟨R,hR⟩ := hh
  refine ⟨R,?_⟩
  filter_upwards [(T.joint (top hq)).eventually hR,T.same_point.filter_mono (P.joint_le _)] with x hx he
  change ‖sideTail _ _ _ ((T.family.point T.line ∘ P.select) x)‖ ≤ Real.exp (R-u*height (top hq) ((T.family.point T.line ∘ P.select) x)) at hx
  rw [he] at hx
  simpa only [sideTail,Pi.sub_apply,comp_apply,Finset.sum_apply] using hx

theorem SideFit.border (hD : L.SideFit bg J D i) (hJ : J ∈ 𝓝 (Complexify.lift y)) :
    Support.Transitions (L.sampleBorder y bg i true) (height i) D.root D.support (sidePiece i D) := by
  intro r
  obtain ⟨R,hR⟩ := hD.transition r
  exact ⟨R,hR.filter_mono (sample_sides hg hs hJ)⟩

theorem NearTree.borders (hD : L.NearTree bg J D hq) (hS : L.SideFit bg J D (top hq))
    (hJ : J ∈ 𝓝 (Complexify.lift y)) (side : Bool) :
    Support.Transitions (L.sampleBorder y bg (top hq) side) (height (top hq)) D.root D.support (sidePiece (top hq) D) := by
  cases side
  · exact hD.border hg hs hJ
  exact hS.border hg hs hJ

end Hilbert16.Flags.Layout

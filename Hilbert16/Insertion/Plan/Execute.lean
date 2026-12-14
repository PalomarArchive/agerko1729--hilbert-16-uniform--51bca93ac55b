module

public import Hilbert16.Insertion.Plan.Output
public import Hilbert16.Insertion.AdjustedReplay
public import Hilbert16.Insertion.Ordered

@[expose] public section

/-! Replay the ordered solves on an augmented placement, to any prescribed accuracy. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
theorem Partial.floor {J : HitFloor} (P : Partial r b hσ n k) (hw : J.Visible C.site.w) :
    ((C.site.floor hw).pull hσ.tendsto_atTop).Visible L.r :=
  ((C.site.floor hw).pull hσ.tendsto_atTop).visible_r.congr P.width

namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)


abbrev x := B.box.atHit ∘ E.S.index

structure Replay (accuracy : ℝ) where
  ξ : ℕ → E.Y.points
  project : E.M.project ∘ ξ = E.z
  matched : E.M.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ B.native ∘ E.x
  run : E.M.Execution E.N ξ E.G E.fields v.states (B.native ∘ E.x) accuracy
  bound : accuracy ≤ k

include d w a hb hu in
theorem execute {J : HitFloor} (hj : (J.pull hσ.tendsto_atTop).Visible L.r)
    {g h : ℝ} (hg : 0 < g) (hgh : g ≤ h) (hle : h ≤ k) (hn : k ≤ n)
    (hr : v.W.Executable s.F L v.states (B.native ∘ B.box.atHit) g h) : Nonempty (E.Replay g) := by
  obtain ⟨ξ,hξ,hh⟩ := E.adjusted.lift
  have ht := E.S.index_inc.tendsto_atTop
  have hm : E.M.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ B.native ∘ E.x := by
    rw [hξ]
    exact (B.box.hits.comp ht).eventually (v.states_eq.symm.filter_mono B.box.ranges_le_nearby)
  have hs : X.available {F} := by rintro _ rfl; exact C.field
  have ha := (E.program d w a hb hu J hj).available d w a hs
  have hp := hg.trans_le (hgh.trans hle)
  have he := E.adjusted.«matches» d w hb hξ hp s.core r (Nat.cast_le.mpr hn) ha E.row
    (fun _ h => E.term h) E.error E.zero hh
  obtain ⟨R⟩ := hr ht (he.weaken hle) hm
  exact ⟨ξ,hξ,hm,R,hgh.trans hle⟩

end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre

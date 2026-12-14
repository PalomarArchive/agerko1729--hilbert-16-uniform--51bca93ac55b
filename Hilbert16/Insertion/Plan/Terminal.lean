module

public import Hilbert16.Insertion.Plan.Change
public import Hilbert16.Insertion.Plan.Centre

@[expose] public section

/-! Simultaneous terminal system for every negligible plan (§8). -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

variable {F : X.box.Scalar}

namespace Vertex.Plan
variable (P : Plan K X F L) (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
include P d w a

theorem finishes (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S,Core B.box.ranges f) :
    View.Finishes B S X F L := by
  induction P with
  | sub σ hi _ ih => exact View.Finishes.sub hb hs d w a σ hi ih
  | identity _ he => exact fun _ _ _ h ho hr => ⟨.done h ho hr (.inl he)⟩
  | small H _ hm => exact fun _ _ _ h ho hr => ⟨.done h ho hr (.first H hm)⟩
  | divide H ho hm _ ih => exact View.Finishes.divide hb hs d w a H ho hm ih
  | simple hf A C ht hh => exact View.Finishes.simple hb hs d w hf C ht hh
  | coarse T hw _ _ ih => exact View.Finishes.coarse hb hs d w T hw ih
  | rescale C T hm _ ih => exact View.Finishes.rescale hb hs d w a C T hm ih

theorem terminal (hb : Core X.box.ranges X.graph.state) (hs : Core X.box.ranges F)
    (hf : F ∈ K.algebra X.chart) : Nonempty ((View.start X {F} L).Finish F) := by
  have ht : ∀ f ∈ ({F} : X.fields),Core X.box.ranges f := by rintro _ rfl; exact hs
  let v := View.start X {F} L
  let s := View.Surface.start X {F} L
  have h : v.Certified := .start (by rintro _ rfl; exact hf)
  have ho : s.Ordered := View.Surface.ordered_start X {F} L
  have hr : s.Square (D:=X.box) v.W.original := by
    apply s.square hb ht _ (Conditioned.subseq X.box id strictMono_id L) L.visible_r 0
    exact .of_forall fun z => (add_zero _).trans (View.include_project X z)
  exact P.finishes d w a hb ht v s (.all s.E) h ho (View.Surface.Regular.all s hr)

end Vertex.Plan

namespace View.Finish
variable (p : (View.start X {F} L).Finish F)

theorem widths : p.v.Widths := p.vWidths (fun _ h => h.elim)

theorem aligned : p.v.address =ᶠ[p.Y.box.nearby] p.g := by
  have h := p.agrees
  rwa [View.start_address,id_comp] at h

theorem signed (w : K.WidthRules) {f : X.box.Scalar} (hf : f ∈ K.algebra X.chart) :
    f ∘ p.v.address ∈ K.algebra p.Y.chart :=
  w.germ (p.pull _ hf) (p.aligned.symm.fun_comp f)

theorem motion : Horizontal (L.pull p.inc.tendsto_atTop) (p.v.address ∘ p.Y.box.atHit) (X.box.atHit ∘ p.σ) := by
  have h := p.shift
  rwa [View.start_address,id_comp] at h

theorem suppressed : Suppressed p.Y.chart (L.pull p.inc.tendsto_atTop) (F ∘ p.v.address) :=
  p.stop.congr (p.aligned.symm.fun_comp F)

theorem jets (d : K.Differential) (w : K.WidthRules) (hf : F ∈ K.algebra X.chart) (k : ℕ) :
    Vanishes (L.pull p.inc.tendsto_atTop) p.Y.box.atHit k (F ∘ p.v.address) :=
  p.suppressed.jets d w (.intro p.Y.graph p.Y.good (p.signed w hf)) k

end View.Finish
end Hilbert16.Insertion

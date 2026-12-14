module

public import Hilbert16.Insertion.Certificate.View
public import Hilbert16.Insertion.ViewStart

@[expose] public section

/-! # Initial and same-domain certificates -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)
namespace Certified
variable {v}

theorem start (h : B.available S) : (View.start B S L).Certified := by
  refine ⟨h,?_,Insertion.Certified.Trace.initial (D:=B.chart) (K:=K) (L:=L) (R:=(Workspace.start B).ring S) (fun c => RawTerm.const c) (includeStart B)⟩
  intro f hf
  have hp : f ∘ (Workspace.start B).original ∈ (Workspace.start B).ring S :=
    RawTerm.input (.inl (.inl (.inl ⟨f,hf,rfl⟩)))
  exact (Insertion.Certified.from_base hp).congr (Eventually.of_forall fun z => congrArg f (include_project B z))

variable (h : v.Certified)
include h

theorem same {T : X.fields} (hc : ∀ f ∈ T,Cleared (D:=X.chart) (v.W.ring S) L v.p f)
    (ha : X.available T) (hv : ∀ f ∈ T,Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p f) :
    ({v with terms:=hc} : View B S X L T).Certified := ⟨ha,hv,h.trace⟩

theorem evaluate (hb : Core B.box.ranges B.graph.state) (hs : ∀ f∈S,Core B.box.ranges f)
    (d : K.Differential) (w : K.WidthRules) {T : X.fields} (he : ∀ f ∈ T,Calculated X.chart L U f) :
    (v.evaluate hb hs he).Certified :=
  ⟨fun _ ht => (v.certified_signed d w h (he _ ht)).mem,fun _ ht => v.certificate hb hs d w h (he _ ht),h.trace⟩

theorem sub (σ : ℕ → ℕ) (hs : StrictMono σ) : (v.sub σ hs).Certified := by
  have hr := (Program.sub X L U σ hs).reads
  have hp : ∀ f∈K.algebra X.chart, f ∘ id ∈ K.algebra (X.sub σ hs).chart :=
    fun _ h => ((GraphRules.Signed.intro X.graph X.good h).sub σ hs).mem
  have hu {f} (hf : Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p f) :
      Insertion.Certified (D:=(X.sub σ hs).chart) K (v.W.ring S) (L.pull hs.tendsto_atTop) v.p f :=
    hf.pull hr.nearby (hr.preserves (L.pull hs.tendsto_atTop).visible_r) hp
  exact ⟨fun _ hf => hp _ (h.available _ hf),fun _ hf => hu (h.terms _ hf),
    ⟨h.trace.analytic,fun a u => hu (h.trace.coordinates a u)⟩⟩

end Certified
end View
end Hilbert16.Insertion

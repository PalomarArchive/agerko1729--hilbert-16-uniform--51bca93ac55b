module

public import Hilbert16.Insertion.First.Setup
public import Hilbert16.Insertion.First.Transfer

@[expose] public section

/-! Read the final dimension-preserving coordinates after
the replay of the lower equations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)


namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)


namespace Return
variable {P} (S : P.Return)

variable {Z : Vertex K} {U : S.Y.fields} {L : HitFloor} {q : Z.points → S.Y.points}
abbrev indices := σ ∘ S.index
theorem indices_inc : StrictMono S.indices := hs.comp S.index_inc

abbrev next (L : HitFloor) := L.pull S.indices_inc.tendsto_atTop
abbrev outputWidth (q : Z.points → S.Y.points) := S.width ∘ q
abbrev outputMap (q : Z.points → S.Y.points) := S.original ∘ q

theorem output_hit (pr : Program K S.Y L U Z (pulled U q) id q) :
    S.outputWidth q ∘ Z.box.atHit =ᶠ[atTop] S.width ∘ S.Y.box.atHit :=
  pr.reads.hits.mono fun _ hi => congrArg _ hi

theorem output_program (hp : Program K X L {F} S.Y U S.indices S.original)
    (hq : Program K S.Y (S.next L) U Z (pulled U q) id q) (hw : S.width ∈ U) (hf : F ∘ S.original ∈ U) :
    Program K X L {F} Z {F ∘ S.outputMap q,S.outputWidth q} S.indices (S.outputMap q) := by
  refine (hp.append S.indices_inc hq).restrict ?_
  rintro _ (rfl|rfl)
  · exact ⟨_,hf,rfl⟩
  exact ⟨_,hw,rfl⟩

def finish (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (p : Z.box.X →L[ℝ] S.Y.box.X) (he : ∀ z,(q z).1 = p z.1) (hr : rank Z.box = rank X.box)
    (hp : Program K X L {F} S.Y U S.indices S.original)
    (hq : Program K S.Y (S.next L) U Z (pulled U q) id q)
    (hw : S.width ∈ U) (hf : F ∘ S.original ∈ U) (hv : (S.next L).Visible (S.width ∘ S.Y.box.atHit))
    (hc : Controls (S.next L) (fderiv ℝ (S.outputMap q) ∘ Z.box.atHit) (fun _ => ContinuousLinearMap.id ℝ _)) :
    C.Finish Z where
  σ := S.indices
  inc := S.indices_inc
  map := S.outputMap q
  first := (W.project.comp S.free).comp p
  free z := (S.original_free _).trans (congrArg (W.project.comp S.free) (he z))
  rank_eq := hr
  width := S.outputWidth q
  pos _ := S.pos _
  small := S.small.comp hq.reads.goes
  joint := S.joint.pull hq.reads.goes hq.reads.joint
  roots := S.roots.along (.projection d w (hq.pull w a) hq.reads.goes p he) hq.reads.goes
  floor := L
  program := S.output_program hp hq hw hf
  visible := hv.congr (S.output_hit hq).symm
  controls := hc

theorem output_germ (pr : Program K S.Y L U Z (pulled U q) id q) :
    JetTest.Germ Z.box ((pivot C.C ∘ S.outputMap q) / S.outputWidth q) (S.ratio ∘ q) :=
  Z.box.hits.eventually (eventually_bind.mp (pr.reads.nearby.eventually S.ratio_eq))

theorem output_escape (h : S.Escape) (pr : Program K S.Y L U Z (pulled U q) id q) :
    JetTest.Germ Z.box ((pivot C.C ∘ S.outputMap q) / S.outputWidth q) (fun _ => S.shift) := by
  have ht := S.output_germ pr
  rw [S.const_ratio h] at ht
  exact ht
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre


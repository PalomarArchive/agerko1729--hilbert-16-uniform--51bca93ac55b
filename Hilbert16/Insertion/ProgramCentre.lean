module

public import Hilbert16.Insertion.ProgramResult

@[expose] public section

/-! Record the ambient system on both sides of a derivative centre. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box Flags
variable {K : GraphRules} (X : Vertex K) (F : X.box.Scalar) (A : X.box.Axis) (m : ℕ)

structure Centre where
  field : F ∈ K.algebra X.chart
  C : A.Contacts F m
  H : StateGraph X.system A.rest
  good : K.good H
  base : H.c = X.graph.c
  agree : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ StateGraph.embed C
  pull : ∀ f ∈ K.algebra X.chart, f ∘ StateGraph.embed C ∈ K.algebra H.chart

theorem has_centre (hf : F ∈ K.algebra X.chart) (hc : Nonempty (A.Contacts F m)) :
    Nonempty (X.Centre F A m) := by
  obtain ⟨C⟩ := hc
  obtain ⟨H,h,hb,he,hp⟩ := K.lower X.graph X.good hf C
  exact ⟨hf,C,H,h,hb,he,hp⟩

namespace Centre
variable {X F A m} (S : X.Centre F A m)

abbrev lower : Vertex K := of S.good
abbrev site : Site X.chart F A m := ⟨S.C,_,S.H.W⟩

theorem placed : K.Placed S.site :=
  .intro X.graph X.good S.field S.C S.H S.good S.base S.agree S.pull

theorem mass : S.C.H ∈ K.algebra S.lower.chart := (K.mass Conditioned.records _ S.placed).1.mem

def sub (σ : ℕ → ℕ) (hs : StrictMono σ) : (X.sub σ hs).Centre F (A.sub σ hs) m where
  field := by
    change F ∈ K.algebra (X.graph.sub σ hs).chart
    rw [(K.subseq X.graph X.good σ hs).2]
    exact S.field
  C := S.C
  H := S.H.sub σ hs
  good := (K.subseq S.H S.good σ hs).1
  base := S.base
  agree := S.agree
  pull := by
    change ∀ (f : X.box.Scalar), f ∈ K.algebra (X.graph.sub σ hs).chart →
      f ∘ StateGraph.embed S.C ∈ K.algebra (S.H.sub σ hs).chart
    rw [(K.subseq X.graph X.good σ hs).2,(K.subseq S.H S.good σ hs).2]
    exact S.pull

theorem site_sub (σ) (hs) : (S.sub σ hs).site = S.site.sub σ hs := rfl

structure Image where
  result : S.lower.Result S.C.H
  lift : Axis.CentreImage S.C result.Y.box
  index : lift.σ = result.R.σ
  forward : lift.forward = result.R.map
  width : ∃ a, lift.width = result.Y.chart.W.monomial a

def Image.data {S : X.Centre F A m} (I : S.Image) : K.conditioned.Image S.site :=
  ⟨I.result.Y.chart,I.result.R,I.result.valid,I.lift,I.index,I.forward,I.width⟩

theorem image (hv : ∃ L : HitFloor, L.Visible S.site.mass) (T : S.lower.Result S.C.H) : Nonempty S.Image := by
  obtain ⟨I,hi,hf,hw⟩ := Chart.image (C := S.C) (D := T.Y.chart) T.R T.mono
    (fun a _ => K.expanded Conditioned.records S.site S.placed hv T.Y.chart T.R T.valid a)
  exact ⟨T,I,hi,hf,hw⟩

end Centre
end Hilbert16.Insertion.Vertex

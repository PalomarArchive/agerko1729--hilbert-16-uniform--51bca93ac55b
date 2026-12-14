module

public import Hilbert16.Insertion.First.Ordinary
public import Hilbert16.Insertion.SquareImage

@[expose] public section

/-! The elimination algebra may be kept fixed while requiring uniform derivative bounds
on every supporting state graph. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules}

namespace GraphRules
variable (d : K.Differential) (w : K.WidthRules)

def withCore : GraphRules where
  algebra := K.algebra
  good := fun {_ _ B} G => K.good G ∧ Core B.ranges G.state
  subseq G h σ hs := ⟨⟨(K.subseq G h.1 σ hs).1,h.2⟩,(K.subseq G h.1 σ hs).2⟩
  ordinary G h _ hg := K.ordinary G h.1 hg
  analytic G h _ hf := K.analytic G h.1 hf
  jet G h _ hf := K.jet G h.1 hf
  normalize G h _ hf := K.normalize G h.1 hf
  order G h _ hf := K.order G h.1 hf
  lower G h F hf A m C := by
    obtain ⟨H,hh,hc,he,hp⟩ := K.lower G h.1 hf C
    let S : (Vertex.of h.1).Centre F A m := ⟨hf,C,H,hh,hc,he,hp⟩
    exact ⟨H,⟨hh,S.graph_core d w h.2⟩,hc,he,hp⟩

theorem withCore_differential : (withCore d w).Differential where
  partials := by
    intro B f h v
    cases h with
    | intro G hg hf => exact .intro G hg (d.partials (.intro G hg.1 hf) v).mem
  inv := by
    intro B f h hs
    cases h with
    | intro G hg hf => exact .intro G hg (d.inv (.intro G hg.1 hf) hs).mem

theorem withCore_width : (withCore d w).WidthRules where
  tame G hg := w.tame G hg.1
  slope := by
    intro B f h hs
    cases h with
    | intro G hg hf => exact w.slope (.intro G hg.1 hf) hs
  germ := w.germ
  insert G hg L P := by
    obtain ⟨hh,hv,hp⟩ := w.insert G hg.1 L P
    refine ⟨⟨hh,?_⟩,hv,hp⟩
    let T := ContinuousLinearMap.snd ℝ (Insertion.X P.E.f) (Insertion.Y P.E.f)
    exact (P.push_core hg.2).along P.graph.goes (Core.clm T tendsto_snd)

theorem withCore_parameters (a : K.Parameters) : (withCore d w).Parameters := by
  intro α D B G hg P
  obtain ⟨hh,hp⟩ := a G hg.1 P
  exact ⟨⟨hh,hg.2.pre (P.old B) (P.goes B)⟩,hp⟩

end GraphRules
end Hilbert16.Insertion

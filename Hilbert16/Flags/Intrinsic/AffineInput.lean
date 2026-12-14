module

public import Hilbert16.Flags.Intrinsic.Extension
public import Hilbert16.Flags.Intrinsic.SourceCover

@[expose] public section

/-! Enlargement of an affine state remains affine. On dependent
scales the node identity enforces faithful transport of rates. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Enlarges
open Flags Complexify Elimination
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {H : StateGraph E J} (P : G.Enlarges H)

include P in
theorem affine_state (h : G.AffineState) : H.AffineState := by
  obtain ⟨p,c,h⟩ := h
  have hv : Affine (fun x => p x + c) := ⟨p,c,fun _ => rfl⟩
  obtain ⟨q,d,hd⟩ := P.reshape.comp (Affine.ident.pair (hv.comp P.affine))
  refine ⟨q,d,?_⟩
  filter_upwards [P.track,P.ambient.eventually h] with x hx he
  exact hx.trans ((congrArg (fun y => P.fill (x.2,y)) he).trans (hd x.2))

lemma dep (i : Fin (D.n+1)) (hi : G.chart.positive i) : H.chart.positive (P.index i) := by
  apply (H.positive_iff _).mpr
  by_contra hn
  have h := P.nodes i 0 0 0
  rw [D.dependent ((G.positive_iff i).mp hi),E.free_node hn] at h
  simp only [map_zero] at h
  exact (Real.exp_ne_zero _) h

theorem covered : Nonempty (G.chart.Cover H.chart P.old) := by
  obtain ⟨p,c,hp⟩ := P.affine
  let s := fun y => extendArrow p y + incline B.Y c
  have he (y) : s (incline J.Y y) = incline B.Y (P.second y) := by
    simp only [s,extendArrow_eq,hp,map_add]
  exact ⟨⟨P.ambient,P.goes,P.index,P.dep,P.scale,s,
    ((extendArrow p).analyticAt _).add analyticAt_const,(he _).trans (congrArg _ P.base),.of_forall fun x => he x.2⟩⟩

end Hilbert16.Insertion.StateGraph.Enlarges

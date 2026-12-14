module

public import Hilbert16.Flags.Intrinsic.Pull

@[expose] public section

/-! An enlargement can add dependent scales that react to previously
solved variables. Its node identity holds before evaluation of any
ordinary state, so one can restore individual scalar arguments. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Elimination Flags
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def Affine (a : X → Y) := ∃ (p : X →L[ℝ] Y) (c : Y),∀ x,a x = p x + c

namespace Affine
variable {a : X → Y} {b : Y → Z} {g : X → Z}

lemma linear (L : X →L[ℝ] Y) : Affine L := ⟨L,0,fun _ => (add_zero _).symm⟩
lemma ident : Affine (id : X → X) := linear (ContinuousLinearMap.id ℝ X)
lemma fst : Affine (Prod.fst : X × Y → X) := linear (ContinuousLinearMap.fst ℝ X Y)
lemma snd : Affine (Prod.snd : X × Y → Y) := linear (ContinuousLinearMap.snd ℝ X Y)
lemma comp (k : Affine b) (h : Affine a) : Affine (b ∘ a) := by
  obtain ⟨p,c,h⟩ := h
  obtain ⟨q,d,k⟩ := k
  exact ⟨q.comp p,q c+d,fun _ => by rw [comp_apply,k,h,map_add,add_assoc];rfl⟩
lemma pair (h : Affine a) (k : Affine g) : Affine (fun x => (a x,g x)) := by
  obtain ⟨p,c,h⟩ := h
  obtain ⟨q,d,k⟩ := k
  exact ⟨p.prod q,(c,d),fun x => Prod.ext (h x) (k x)⟩
lemma analytic (h : Affine a) (x) : AnalyticAt ℝ a x := by
  obtain ⟨p,c,h⟩ := h
  rw [funext h]
  exact (p.analyticAt x).add analyticAt_const
lemma derivative (h : Affine a) : ∃ u : X →L[ℝ] Y,∀ x,HasFDerivAt a u x := by
  obtain ⟨p,c,h⟩ := h
  rw [funext h]
  exact ⟨p,fun _ => p.hasFDerivAt.add_const c⟩
end Affine

variable {α β γ : Type} {D : System α} {E : System β} {T : System γ} {B J K : Box}
  (G : StateGraph D B) (H : StateGraph E J)

structure Enlarges where
  first : J.X →L[ℝ] B.X
  second : J.Y → B.Y
  fill : J.Y × D.box.Y → E.box.Y
  affine : Affine second
  reshape : Affine fill
  inputs : Tendsto first J.free B.free
  base : second J.b = B.b
  index : Fin (D.n+1) → Fin (E.n+1)
  nodes : ∀ i x v y,D.node i (G.free (first x),y) = E.node (index i) (H.free x,fill (v,y))
  track : H.state =ᶠ[J.nearby] fun x => fill (x.2,G.state (first x.1,second x.2))

namespace Enlarges
variable {G H} {I : StateGraph T K} (P : G.Enlarges H)

abbrev old (q : J.X × J.Y) : B.X × B.Y := (P.first q.1,P.second q.2)

lemma old_affine : Affine P.old := ((Affine.linear P.first).comp Affine.fst).pair (P.affine.comp Affine.snd)

lemma goes : Tendsto P.old J.ranges B.ranges := by
  have h := (P.affine.analytic J.b).continuousAt.tendsto
  rw [P.base] at h
  exact (P.inputs.comp tendsto_fst).prodMk (h.comp tendsto_snd)

lemma ambient : Tendsto P.old J.nearby B.nearby :=
  Box.nearby_map P.goes (.of_forall fun x => (P.old_affine.analytic x).continuousAt)

lemma scale (i : Fin (D.n+1)) : G.W.Z i.rev ∘ P.old =ᶠ[J.nearby] H.W.Z (P.index i).rev := by
  filter_upwards [P.track] with q h
  simp only [W,System.W,comp_apply,Fin.rev_rev,push,h]
  exact P.nodes i _ _ _

def self (G : StateGraph D B) : G.Enlarges G where
  first := ContinuousLinearMap.id ℝ _
  second := id
  fill := Prod.snd
  affine := .ident
  reshape := .snd
  inputs := tendsto_id
  base := rfl
  index := id
  nodes _ _ _ _ := rfl
  track := .rfl

def append (Q : H.Enlarges I) : G.Enlarges I where
  first := P.first.comp Q.first
  second := P.second ∘ Q.second
  fill w := Q.fill (w.1,P.fill (Q.second w.1,w.2))
  affine := P.affine.comp Q.affine
  reshape := Q.reshape.comp (Affine.fst.pair (P.reshape.comp ((Q.affine.comp Affine.fst).pair Affine.snd)))
  inputs := P.inputs.comp Q.inputs
  base := (congrArg P.second Q.base).trans P.base
  index := Q.index ∘ P.index
  nodes i x v y := (P.nodes i (Q.first x) (Q.second v) y).trans (Q.nodes _ x v _)
  track := by
    filter_upwards [Q.track,Q.ambient.eventually P.track] with q hq hp
    exact hq.trans (congrArg (fun t => Q.fill (q.2,t)) hp)

end Enlarges
end Hilbert16.Insertion.StateGraph

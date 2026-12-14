module

public import Hilbert16.Insertion.ProgramLift

@[expose] public section

/-! Transport the independent slots with a program for their
projection at every floor seeing all the moved widths. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
  {B : Box} {I : D.Copy} {S : Slots D E} {K : GraphRules}
  {U : Set (Space E.f → ℝ)} {G : StateGraph I.sys B} {p : ℕ → Space E.f}

namespace Slots.Transport
variable (P : S.Transport K U G p)

def output (R : Set B.Scalar) := pulled R P.proj.old ∪ pulled U P.H.push

def Carries (hg : K.good G) := ∀ (L : HitFloor) (R : Set B.Scalar),
  (∀ u ∈ U, L.Visible (u ∘ p)) →
    Program K (Vertex.of hg) L R (Vertex.of P.good) (P.output R) P.σ P.proj.old

end Slots.Transport

def Slots.Transferable (S : Slots D E) (K : GraphRules) (U : Set (Space E.f → ℝ)) :=
  ∀ {I : D.Copy} {B : Box} (G : StateGraph I.sys B) (hg : K.good G) p, E.Vicinity p atTop →
    (∀ i, S.old (p i) = G.push (B.atHit i)) → ∃ P : S.Transport K U G p, P.Carries hg ∧
      (Tendsto G.free B.free D.box.drift → Tendsto P.H.free P.box.free E.box.drift)

theorem Slots.transfer_empty (K : GraphRules) : (Slots.empty D).Transferable K ∅ := by
  intro I B G hg p _ he
  let R := Graph.vacuous G
  have hold : (R.old : _ → _) = id := funext Graph.vacuous_old
  let P : (Slots.empty D).Transport K ∅ G p :=
    ⟨id,strictMono_id,I,B,G,hg,R,(fun i => (he i).symm),
      (fun _ => Graph.vacuous_old _),by rw [hold]; exact fun _ h => h,by simp⟩
  refine ⟨P,fun L V _ => ?_,id⟩
  have hV : P.output V = V := by
    change pulled V R.old ∪ pulled ∅ G.push = V
    simp [pulled,hold]
  rw [hV]
  exact (Program.evaluate (Vertex.of hg) L V V fun _ h => .input h).germ
    (Eventually.of_forall fun _ => (Graph.vacuous_old _).symm)

theorem GraphLift.transferable {B : Box} {G : StateGraph D B} {L : HitFloor}
    (P : GraphLift G (clock L)) (W : K.WidthRules) : P.slots.Transferable K {P.T.width} := by
  intro I C H hg p t hp
  have hl := (P.T.grows ((Reexpansion.time L).comp P.R.inc.tendsto_atTop) P.E.box.b).comp P.E.box.hits
  have hs := t.grows P.T.log_form hl
  let A : Addition I.sys.f P.E.f := P.T.add
  obtain ⟨J⟩ := transport_lift H A p P.graph.total t hp hs
  let Q := J.lift A
  obtain ⟨hq,hw,hf⟩ := W.insert H hg J.L Q
  let R : P.slots.Graph H (J := J.newPoint.copy) Q.graph :=
    { split := ContinuousLinearEquiv.refl ℝ Q.box.Y
      states q := Prod.ext (A.project_fill _ _) (A.take_fill _ _)
      goes := Q.goes }
  have he : Q.T.width = P.T.width :=
    congrArg (fun f : Space P.E.f → ℝ => Real.exp ∘ (-f)) (J.width A)
  have ha (i) := (Q.at_state i).trans (J.hit A i)
  let M : P.slots.Transport K {P.T.width} H p := ⟨Q.σ,Q.inc,J.newPoint.copy,Q.box,Q.graph,hq,R,
    ha,Q.hit,hf,by rintro _ rfl; rw [← he]; exact hw⟩
  have hd : Tendsto M.H.free M.box.free P.E.box.drift := by
    change Tendsto id (map Q.box.x atTop) P.E.box.drift
    rw [tendsto_map'_iff]
    exact ((P.E.box.translates t.far t.drift).comp Q.inc.tendsto_atTop).congr'
      (Eventually.of_forall fun i => congrArg Prod.fst (J.hit A i).symm)
  refine ⟨M,fun L U h => ?_,fun _ => hd⟩
  have hv : (L.pull Q.inc.tendsto_atTop).Visible (Q.graph.chart.values Q.liftWidth) := by
    refine ((h P.T.width rfl).pull Q.inc.tendsto_atTop).congr (Eventually.of_forall fun i => ?_)
    change P.T.width (p (Q.σ i)) = Q.T.width (Q.push (Q.box.atHit i))
    rw [he,ha]
  refine (Program.slot (Vertex.of hg) L U Q hq hv).restrict ?_
  rintro _ (hu|⟨_,rfl,rfl⟩)
  · exact .inr hu
  exact .inl (congrArg (· ∘ Q.push) he.symm)

end Hilbert16.Insertion

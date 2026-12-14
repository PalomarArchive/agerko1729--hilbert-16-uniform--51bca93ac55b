module

public import Hilbert16.Insertion.SurfaceAdd

@[expose] public section

/-! Adding one width slot or one scalar parameter. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}

namespace Surface
variable (s : u.Surface) (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)

def parameter (P : Parameter) (hp : K.good (P.graph X.graph)) : (u.parameter P hp).Surface := by
  let i : u.W.Ord →L[ℝ] u.W.parameter.Ord :=
    (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.inl ℝ _ ℝ))
  have hr := (Program.param X L U P hp).reads
  let h : Project u (u.parameter P hp) (P.old X.box) :=
    ⟨u.W.param,hr.nearby,.rfl,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  refine s.extend h (P.goes X.box) i (fun _ => rfl) (fun _ he => Prod.ext he rfl) ?_ hb hs
  change Module.finrank ℝ (B.box.Y × u.W.slots.V × (u.W.P × ℝ)) =
    Module.finrank ℝ (X.box.Y × ℝ) + Module.finrank ℝ s.E
  have hh := s.dim
  simp only [Workspace.Ord,Module.finrank_prod] at hh ⊢
  omega

def slot {M : HitFloor} (P : GraphLift X.graph (clock M)) (hp : K.good P.graph)
    (hv : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth)) :
    (u.slot P hp hv).Surface := by
  let i : u.W.Ord →L[ℝ] (u.slotW P).Ord :=
    (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.inl ℝ _ P.T.add.Extra).prodMap (ContinuousLinearMap.id ℝ _))
  have hr := (Program.slot X L U P hp hv).reads
  let h : Project u (u.slot P hp hv) P.old :=
    ⟨u.W.slot (.one P),hr.nearby,u.slot_drop P hp hv,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  refine s.extend h P.goes i (fun _ => Prod.ext (map_zero P.slots.first) rfl)
    (fun _ he => Prod.ext he rfl) ?_ hb hs
  change Module.finrank ℝ (B.box.Y × (u.W.slots.V × P.T.add.Extra) × u.W.P) =
    Module.finrank ℝ (X.box.Y × P.T.add.Extra) + Module.finrank ℝ s.E
  have hh := s.dim
  simp only [Workspace.Ord,Module.finrank_prod] at hh ⊢
  omega

end Surface

end View
end Hilbert16.Insertion

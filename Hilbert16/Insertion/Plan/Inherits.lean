module

public import Hilbert16.Insertion.SurfaceSystem

@[expose] public section

/-! # Preservation of the previous equations under an ordered extension -/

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
variable {s : u.Surface} {t : v.Surface} {r : w.Surface}

structure Inherits (s : u.Surface) (t : v.Surface) (g : Y.points → X.points) where
  project : Project u v g
  More : Type
  [grp : NormedAddCommGroup More]
  [sp : NormedSpace ℝ More]
  [fin : FiniteDimensional ℝ More]
  rows : t.E ≃L[ℝ] s.E × More
  old : ∀ z,(rows (t.F z)).1 = s.F (project.proj.drop z)

attribute [instance] Inherits.grp Inherits.sp Inherits.fin

namespace Inherits
variable (a : s.Inherits t g)

def append (b : t.Inherits r q) : s.Inherits r (g ∘ q) where
  project := a.project.append b.project
  More := a.More × b.More
  rows := (b.rows.trans (a.rows.prodCongr (ContinuousLinearEquiv.refl ℝ _))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)
  old z := (congrArg (fun y => (a.rows y).1) (b.old z)).trans (a.old _)

def germ {p : Y.points → X.points} (he : g =ᶠ[Y.box.nearby] p) : s.Inherits t p :=
  ⟨a.project.germ he,a.More,a.rows,a.old⟩

end Inherits

abbrev Empty := Fin 0 → ℝ

variable (s)
def inherits_same {T : X.fields} (h : ∀ f∈T,Cleared (D:=X.chart) (u.W.ring S) L u.p f) :
    s.Inherits (s.same h) id where
  project := ⟨.same u.W,tendsto_id,.rfl,fun _ _ h => h⟩
  More := Empty
  rows := (ContinuousLinearEquiv.prodUnique ℝ s.E Empty).symm
  old _ := rfl

def inherits_sub (σ : ℕ → ℕ) (hi : StrictMono σ) : s.Inherits (s.sub σ hi) id where
  project :=
    let hr := (Program.sub X L U σ hi).reads
    ⟨.same u.W,hr.nearby,.rfl,hr.preserves (L.pull hi.tendsto_atTop).visible_r⟩
  More := Empty
  rows := (ContinuousLinearEquiv.prodUnique ℝ s.E Empty).symm
  old _ := rfl

variable (hb hs)
def inherits_parameter (P : Parameter) (hp : K.good (P.graph X.graph)) :
    s.Inherits (s.parameter hb hs P hp) (P.old X.box) where
  project :=
    let hr := (Program.param X L U P hp).reads
    ⟨u.W.param,hr.nearby,.rfl,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  More := Empty
  rows := (ContinuousLinearEquiv.prodUnique ℝ s.E Empty).symm
  old _ := rfl

def inherits_slot {M : HitFloor} (P : GraphLift X.graph (clock M)) (hp : K.good P.graph)
    (hv : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth)) :
    s.Inherits (s.slot hb hs P hp hv) P.old where
  project :=
    let hr := (Program.slot X L U P hp hv).reads
    ⟨u.W.slot (.one P),hr.nearby,u.slot_drop P hp hv,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  More := Empty
  rows := (ContinuousLinearEquiv.prodUnique ℝ s.E Empty).symm
  old _ := rfl

def inherits_solve {F : X.box.Scalar} {C : X.box.Axis} {z : C.rest.Scalar}
    (ht : C.RootGraph F z) {H : StateGraph X.system C.rest} (hh : K.good H)
    (he : H.push =ᶠ[C.rest.nearby] X.graph.push ∘ C.plan z)
    (hf : Cleared (D:=X.chart) (u.W.ring S) L u.p F)
    (hd : Cleared.Preserves (u.W.ring S) X.chart H.chart L L u.p (C.plan z))
    {T : (Vertex.of hh).fields}
    (hT : ∀ f∈T,Cleared (D:=H.chart) (u.W.ring S) L (u.p ∘ C.plan z) f)
    (e : u.Equation F) : s.Inherits (s.solve hb hs ht hh he hf hd hT e) (C.plan z) where
  project := ⟨.same u.W,ht.nearby,.rfl,hd⟩
  More := ℝ
  rows := ContinuousLinearEquiv.refl ℝ (s.E × ℝ)
  old _ := rfl

end Surface
end View
end Hilbert16.Insertion


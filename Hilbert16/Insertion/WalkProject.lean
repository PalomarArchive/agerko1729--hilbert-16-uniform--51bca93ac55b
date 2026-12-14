module

public import Hilbert16.Insertion.WorkspaceAppend
public import Hilbert16.Insertion.ProgramView

@[expose] public section

/-! Earlier denominators survive on the final graph even if they
are not part of the final output. -/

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

structure Project (u : View B S X L U) (v : View B S Y J T) (g : Y.points → X.points) where
  proj : u.W.Prefix v.W
  near : Tendsto g Y.box.nearby X.box.nearby
  square : proj.drop ∘ v.p =ᶠ[Y.box.nearby] u.p ∘ g
  keep : Cleared.Preserves (u.W.ring S) X.chart Y.chart L J u.p g

namespace Project
variable (h : Project u v g)

theorem divisor {f : u.W.Inputs → ℝ} (hf : f ∈ u.W.ring S) (hd : Divisor X.chart L (f ∘ u.p)) :
    Divisor Y.chart J ((f ∘ h.proj.drop) ∘ v.p) :=
  (h.keep _ hf hd).congr (h.square.symm.fun_comp f)

include h in
theorem clears {f} (hf : Cleared (D := X.chart) (u.W.ring S) L u.p f) :
    Cleared (D := Y.chart) (v.W.ring S) J v.p (f ∘ g) := by
  obtain ⟨a,ha,b,hb,hd,he⟩ := hf
  exact ⟨_,h.proj.raw S ha,_,h.proj.raw S hb,h.divisor hb hd,
    EventuallyEq.trans (h.near.eventually he) (h.square.symm.fun_comp (a/b))⟩

def append (k : Project v w q) : Project u w (g ∘ q) where
  proj := h.proj.append k.proj
  near := h.near.comp k.near
  square := (k.square.fun_comp h.proj.drop).trans (k.near.eventually h.square)
  keep f hf hd := (k.keep _ (h.proj.raw S hf) (h.divisor hf hd)).congr (k.near.eventually (h.square.fun_comp f))

def germ {p} (he : g =ᶠ[Y.box.nearby] p) : Project u v p :=
  ⟨h.proj,h.near.congr' he,h.square.trans (he.fun_comp u.p),
    fun f hf hd => (h.keep f hf hd).congr (he.fun_comp (f ∘ u.p))⟩

end Project

theorem Walk.project (h : Walk B S hb hs u v σ g) : Nonempty (Project u v g) := by
  induction h with
  | same v => exact ⟨.same v.W,tendsto_id,.rfl,fun _ _ h => h⟩
  | @sub X L U v σ hi =>
    have hr := (Program.sub X L U σ hi).reads
    exact ⟨.same v.W,hr.nearby,.rfl,hr.preserves (L.pull hi.tendsto_atTop).visible_r⟩
  | @param X L U v P hp =>
    have hr := (Program.param X L U P hp).reads
    exact ⟨v.W.param,hr.nearby,.rfl,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  | @slot X L U v J P hp hv =>
    have hr := (Program.slot X L U P hp hv).reads
    exact ⟨v.W.slot (.one P),hr.nearby,v.slot_drop P hp hv,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  | solve v ht _ _ _ hd => exact ⟨.same v.W,ht.nearby,.rfl,hd⟩
  | append _ _ ih ik => exact ⟨ih.some.append ik.some⟩
  | germ _ he ih => exact ⟨ih.some.germ he⟩

end View
end Hilbert16.Insertion

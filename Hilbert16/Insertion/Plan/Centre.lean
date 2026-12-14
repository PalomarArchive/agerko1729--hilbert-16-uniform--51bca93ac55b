module

public import Hilbert16.Insertion.Plan.Graph

@[expose] public section

/-! Finish the graph cases of a negligible plan via the lower coefficient mass. -/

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


variable {F : X.box.Scalar} {H : Y.box.Scalar} {s : u.Surface} {b : RowSplit s.E}

namespace Finishes
variable (hb hs) (d : K.Differential) (r : K.WidthRules)
include hb hs d r
variable {A : X.box.Axis} {m : ℕ}

theorem coarse (C : X.Centre F A m) (hw : L.Negligible C.site.w)
    (hi : Finishes B S C.lower C.C.H L) : Finishes B S X F L := by
  intro u s b hu ho hr
  have ht := A.root_contact C.C
  have he := Horizontal.centre C.C hw
  have hd : Cleared.Preserves (u.W.ring S) X.chart C.H.chart L L u.p (StateGraph.embed C.C) :=
    fun _ _ h => h.near r ht C.agree he
  have hc := u.certified_model hb hs hu
  have hf := hu.terms F rfl
  have hk : K.Signed X.chart F := .intro X.graph X.good C.field
  have hp : Insertion.Certified (D:=C.H.chart) K (u.W.ring S) L (u.p ∘ StateGraph.embed C.C) C.C.H := by
    rw [← GraphRules.preMass_eq (B:=X.chart) C.C]
    exact (hc.mass hf C.C).pull ht.nearby hd C.pull
  have hm := C.C.order
  refine graph hb hs d r ht C.good C.agree C.pull he hu ho hr (hc.jet hf (m-1) A.dir)
    (GraphRules.Signed.pivot C.C hk).mem C.mass hp (k:=power m 0) (power_pos (by omega)) ?_ hi
  refine .of_forall fun z => ?_
  have heq : C.C.coeff z 0 = F (A.plan C.C.base z) := by rw [Contact.coeff,vertical_zero]; rfl
  rw [← heq]
  exact (member_le_mass (m:=m) (c:=C.C.coeff z) (by omega)).trans (le_abs_self _)

theorem simple (hf : F ∈ K.algebra X.chart) (C : A.Simple F)
    (ht : A.RootGraph F (ZeroGraph.central C)) (hh : L.Negligible (X.chart.values F)) :
    Finishes B S X F L := by
  intro u s b hu ho hr
  obtain ⟨c,hc,hd⟩ := ht.simple
  have hder : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c) := by
    rw [← A.jets]; exact hd.comp A.put_limit
  obtain ⟨H,hg,_,_,he,hp⟩ := r.simple_graph X.good hf C ht.base hc hder
  have hm := Horizontal.simple C hh
  have hz : Insertion.Certified (D:=H.chart) K (u.W.ring S) L (u.p ∘ ZeroGraph.embed C) 0 :=
    (Insertion.Certified.ring K (u.W.ring S) L _).zero_mem
  refine graph hb hs d r ht hg he hp hm hu ho hr (hu.terms F rfl) hf
    (K.algebra H.chart).zero_mem hz (k:=1) one_pos ?_ ?_
  · filter_upwards [ht.zero] with z hz
    rw [pow_one,show F _ = 0 from hz,Pi.zero_apply]
  exact fun _ _ _ h h₁ h₂ => ⟨Finish.done h h₁ h₂ (.inl .rfl)⟩

end Finishes
end View
end Hilbert16.Insertion

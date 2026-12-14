module

public import Hilbert16.Insertion.First.Finish

@[expose] public section

/-! Coordinates of the returned chart in the derivative-centre
sheet. Restoration gives the original map on whole neighborhoods. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}

theorem AffineCore.comp [CompleteSpace E] [CompleteSpace H] (h : AffineCore q g)
    (hf : AffineCore l f) (ht : Tendsto f l q) : AffineCore l (g ∘ f) := by
  obtain ⟨J,u,hu,rfl⟩ := h
  obtain ⟨M,b,hb,he⟩ := hf.post J
  refine ⟨M,_,hb.add (hf.along ht hu),funext fun z => ?_⟩
  change (J ∘ f) z + u (f z) = M z + (b z + u (f z))
  rw [he,add_assoc]

namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}

abbrev forward := changePivot C.C ∘ T.map

theorem forward_hits : ∀ᶠ i in atTop, T.forward (Y.box.atHit i) = (A.rest.atHit (T.σ i),A.w F m (T.σ i)) := by
  filter_upwards [T.hits] with i hi
  rw [forward,comp_apply,hi,changePivot,read_pivot]
  rfl

theorem forward_goes : Tendsto T.forward Y.box.ranges (A.rest.ranges ×ˢ 𝓝 0) :=
  (change_goes C.C).comp T.goes

variable (d : K.Differential) (w : K.WidthRules)
include d w

theorem forward_affine (a : K.Parameters) : AffineCore Y.box.ranges T.forward :=
  AffineCore.comp (change_formula C.C (C.pivot_core d w)) (T.affine d w a) T.goes

theorem recover : realize C.C ∘ T.forward =ᶠ[Y.box.nearby] T.map :=
  (T.program.reads.nearby.eventually (change_recover C.C (C.pivot_core d w))).mono fun _ hz => hz.2

def calibrated : Axis.Calibrated C.C Y.box where
  σ := T.σ
  inc := T.inc
  forward := T.forward
  width := T.width
  hit := T.forward_hits
  continuous := by
    have hc : AffineCore X.box.ranges (changePivot C.C) := change_formula C.C (C.pivot_core d w)
    exact (Y.box.hits.eventually ((T.goes.eventually hc.analytic).and T.smooth)).mono
      fun _ hz => (hz.1.comp hz.2).continuousAt
  unit := Eventually.of_forall fun _ => Eventually.of_forall fun z => (T.pos z).ne'
  unique := by
    filter_upwards [T.unique,Y.box.hits.eventually (eventually_bind.mp (T.recover d w))] with i hi he
    filter_upwards [hi,he] with z hz hu hv
    exact hz (hu.symm.trans ((congrArg (realize C.C) hv).trans he.self_of_nhds))

theorem same : (T.calibrated d w).project =ᶠ[Y.box.nearby] T.map := T.recover d w

theorem range : (T.calibrated d w).Range := by
  have h := T.forward_goes.comp (Y.box.slice_limit Y.box.b)
  refine ⟨T.dimension,?_,tendsto_snd.comp (tendsto_fst.comp h),tendsto_snd.comp h⟩
  filter_upwards [(show Tendsto Prod.fst Y.box.slices atTop from tendsto_fst).eventually T.hits] with u hu
  change (T.map (Y.box.slice u)).1 = X.box.x (T.σ u.1)
  exact (T.free _).trans ((T.free (Y.box.atHit u.1)).symm.trans (congrArg Prod.fst hu))

end Finish
end Vertex.Centre
end Hilbert16.Insertion


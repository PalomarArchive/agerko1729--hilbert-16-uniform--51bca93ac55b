module

public import Hilbert16.Insertion.Certificate.Trace
public import Hilbert16.Insertion.TraceRoot

@[expose] public section

/-! # Restriction through a visible regular equation with a signed Jacobian -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Certified
open Elimination Box
variable {K : GraphRules} {X : Type} {D : Chart} {L U : HitFloor} {R : Subring (X → ℝ)}
    {p : D.box.X × D.box.Y → X} {A : D.box.Axis} {t : A.rest.Scalar} {n : ℕ}
    (V : Scales A.rest n) {f : D.Scalar} (d : K.Differential) (w : K.WidthRules)
    (ht : A.RootGraph f t) (hd : Cleared.Preserves R D ⟨A.rest,n,V⟩ L U p (A.plan t))
    (hp : ∀ g ∈ K.algebra D, g ∘ A.plan t ∈ K.algebra ⟨A.rest,n,V⟩)
    (hm : Model K R D L p) (hf : Certified K R L p f) (hs : K.Signed D f)
include d w ht hd hp hm hf hs

theorem restriction (v : A.rest.X × A.rest.Y) :
    Certified (D:=⟨A.rest,n,V⟩) K R U (p ∘ A.plan t) (Scales.diff t v) := by
  have ha := (hm.smooth hf).filter_mono D.box.ranges_le_nearby
  obtain ⟨c,hc,hu⟩ := ht.derivative_limit ha
  let J := Scales.diff f (0,A.dir)
  have hv := stable_of_limit (hu.mono_left D.box.ranges_le_nearby) hc
  have hi : Certified K R L p J⁻¹ :=
    (hm.diff hf _).inv ⟨JointFactor.of_limit hc (hu.mono_left D.box.ranges_le_nearby),hv.visible L,hu.eventually_ne hc⟩
      (d.partials hs _).mem w
  exact (((hm.diff hf (A.flat v)).neg.mul hi).pull ht.nearby hd hp).congr (ht.derivative ha v).symm

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Trace.root (h : Trace K R D L p) : Trace K R ⟨A.rest,n,V⟩ U (p ∘ A.plan t) := by
  have ha : ∀ᶠ z in A.rest.nearby, AnalyticAt ℝ (A.plan t) z :=
    eventually_bind.mpr (ht.plan_analytic.mono fun _ hz => hz.eventually_analyticAt)
  have hb := ht.nearby.eventually h.analytic
  refine ⟨(ha.and hb).mono (fun _ hz => hz.2.comp hz.1),fun a v => ?_⟩
  have hx := (h.coordinates a (A.flat v)).pull ht.nearby hd hp
  have hy := (h.coordinates a (0,A.dir)).pull ht.nearby hd hp
  have he := restriction V d w ht hd hp hm hf hs v
  refine (hx.add (he.mul hy)).congr ?_
  filter_upwards [ht.near_analytic,ha,hb] with z hz ha hb
  rw [Cleared.velocity,fderiv_comp z hb.differentiableAt ha.differentiableAt,ContinuousLinearMap.comp_apply,
    A.plan_diff hz.differentiableAt]
  simp only [map_add,map_smul,smul_eq_mul,Pi.add_apply,Pi.mul_apply,comp_apply,Cleared.velocity]

end Hilbert16.Insertion.Certified


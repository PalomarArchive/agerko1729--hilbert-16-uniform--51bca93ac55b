module

public import Hilbert16.Insertion.ChartTrace

@[expose] public section

/-! The original transverse coordinate and the remaining
ordinary variables are recovered by affine maps. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Cleared
open Elimination Box
variable {X : Type} {D : Chart} {L U : HitFloor} {R : Subring (X → ℝ)} {p : D.box.X × D.box.Y → X}
  {A : D.box.Axis} {t : A.rest.Scalar} {n : ℕ} (V : Scales A.rest n) {f : D.Scalar}
  (ht : A.RootGraph f t) (hd : Preserves R D ⟨A.rest,n,V⟩ L U p (A.plan t))

def Ordinary (R : Subring (X → ℝ)) (D : Chart) (L : HitFloor) (p : D.box.X × D.box.Y → X) :=
  ∀ u : D.box.Y →L[ℝ] ℝ, Cleared R L p (u ∘ Prod.snd)

include ht hd

theorem Ordinary.root (h : Ordinary R D L p) (hc : ∀ c, (fun _ => c) ∈ R) :
    Ordinary R ⟨A.rest,n,V⟩ U (p ∘ A.plan t) ∧
      Cleared (D := ⟨A.rest,n,V⟩) R U (p ∘ A.plan t) t := by
  have hu (a : A.E × ℝ →L[ℝ] ℝ) :
      Cleared (D := ⟨A.rest,n,V⟩) R U (p ∘ A.plan t) (fun z => a (z.2,t z)) := by
    let b := a.comp A.e.symm.toContinuousLinearMap
    have hr := (h b).add (from_base (p := p) (hc (-b A.origin)))
    refine (hr.pull ht.nearby hd).congr (Eventually.of_forall fun z => ?_)
    change b (A.origin + A.e (z.2,t z)) + -(b A.origin) = _
    rw [map_add,add_comm (b A.origin),add_neg_cancel_right]
    exact congrArg a (A.e.symm_apply_apply _)
  exact ⟨fun u => hu (u.comp (ContinuousLinearMap.fst ℝ A.E ℝ)),hu (ContinuousLinearMap.snd ℝ A.E ℝ)⟩

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem ChartTrace.root (h : ChartTrace R D L p) (hm : Model R D L p) (ho : Ordinary R D L p)
    (hf : Cleared R L p f) : ChartTrace R ⟨A.rest,n,V⟩ U (p ∘ A.plan t) := by
  let E : Chart := ⟨A.rest,n,V⟩
  have he := hm.root V hf ht hd
  have hv := (ho.root V ht hd hm.constants).2
  have ha : ∀ᶠ z in A.rest.nearby, AnalyticAt ℝ (A.plan t) z :=
    eventually_bind.mpr (ht.plan_analytic.mono fun _ hz => hz.eventually_analyticAt)
  have hb := ht.nearby.eventually h.analytic
  refine ⟨(ha.and hb).mono (fun _ hz => hz.2.comp hz.1),fun a v => ?_⟩
  have hx := (h.coordinates a (A.flat v)).pull ht.nearby hd
  have hy := (h.coordinates a (0,A.dir)).pull ht.nearby hd
  refine (hx.add ((he.diff hv v).mul hy)).congr ?_
  filter_upwards [ht.near_analytic,ha,hb] with z hz ha hb
  rw [velocity,fderiv_comp z hb.differentiableAt ha.differentiableAt,ContinuousLinearMap.comp_apply,
    A.plan_diff hz.differentiableAt]
  simp only [map_add,map_smul,smul_eq_mul,Pi.add_apply,Pi.mul_apply,comp_apply,velocity]

end Hilbert16.Insertion.Cleared

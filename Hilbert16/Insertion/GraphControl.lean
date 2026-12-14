module

public import Hilbert16.Insertion.LinearControl

@[expose] public section

/-! Passing inverse control through an ordinary graph. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.GraphLift
open Elimination Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} (P : GraphLift G (clock L))

def join : Space P.E.f × (B.X × B.Y) →L[ℝ] P.box.X × P.box.Y :=
  let a := ContinuousLinearMap.fst ℝ (Space P.E.f) (B.X × B.Y)
  let b := ContinuousLinearMap.snd ℝ (Space P.E.f) (B.X × B.Y)
  ((ContinuousLinearMap.fst ℝ _ _).comp a).prod
    (((ContinuousLinearMap.snd ℝ _ _).comp b).prod
      (P.T.add.take.comp ((ContinuousLinearMap.snd ℝ _ _).comp a)))

theorem reconstruct (x) : P.join (P.push x,P.old x) = x :=
  Prod.ext rfl (Prod.ext rfl (P.T.add.take_fill _ _))

theorem derivative (x) (h : DifferentiableAt ℝ P.push x) (v) :
    P.join (fderiv ℝ P.push x v,P.old v) = v := by
  have he : id =ᶠ[𝓝 x] (P.join ∘ fun z => (P.push z,P.old z)) :=
    Eventually.of_forall fun z => (P.reconstruct z).symm
  have hu := ((P.join.hasFDerivAt.comp x (h.hasFDerivAt.prodMk P.old.hasFDerivAt)).congr_of_eventuallyEq he).unique
    (hasFDerivAt_id x)
  exact DFunLike.congr_fun hu v

def jacobian (x : P.box.X × P.box.Y) := P.old.prod (fderiv ℝ P.liftWidth x)

theorem commute {x} (h : DifferentiableAt ℝ P.push x) (k : DifferentiableAt ℝ G.push (P.old x)) :
    (P.T.jacobian (P.push x)).comp (fderiv ℝ P.push x) =
      ((fderiv ℝ G.push (P.old x)).comp P.old).prod (fderiv ℝ P.liftWidth x) := by
  have he : G.push ∘ P.old =ᶠ[𝓝 x] P.T.old ∘ P.push := Eventually.of_forall fun z => (P.square z).symm
  have hh := ((P.T.old.hasFDerivAt.comp x h.hasFDerivAt).congr_of_eventuallyEq he).unique
    (k.hasFDerivAt.comp x P.old.hasFDerivAt)
  have hv : DifferentiableAt ℝ P.T.width (P.push x) := ((P.T.add.log_spec P.E.M.valid).1 _).neg.rexp.differentiableAt
  have hu := (hv.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  exact ContinuousLinearMap.ext fun v => Prod.ext (DFunLike.congr_fun hh v) (DFunLike.congr_fun hu.symm v)

variable {ι : Type*} {l : Filter ι} {U : Floor l} {p : ι → P.box.X × P.box.Y}

set_option maxHeartbeats 500000 in
theorem controls (hg : G.Tame) (hp : Tendsto p l P.box.ranges) (hv : U.Visible (P.liftWidth ∘ p)) :
    Controls U (P.jacobian ∘ p) (fun _ => ContinuousLinearMap.id ℝ (P.box.X × P.box.Y)) := by
  let s := P.push ∘ p
  have hs : Tendsto s l P.E.box.ranges := P.graph.goes.comp hp
  have hT := P.T.controls (P.E.ordered hs) (Floor.moderate_of_limit (tendsto_snd.comp hs)) hv
    ((P.T.grows ((Reexpansion.time L).comp P.R.inc.tendsto_atTop) _).comp hs)
  let a := fun _ : ι => P.old
  let b := fderiv ℝ P.liftWidth ∘ p
  have ha : Controls U (P.jacobian ∘ p) a := Controls.fst a b
  have hb : Controls U (P.jacobian ∘ p) b := Controls.snd a b
  have hu : ∀ᶠ i in l, DifferentiableAt ℝ P.push (p i) := hp.eventually (P.tame hg).push.diff
  have hc := (ha.post (hg.push.moderate (P.goes.comp hp))).pair hb
  have ht : Controls U (P.jacobian ∘ p) (fderiv ℝ P.push ∘ p) := by
    apply hT.recover
    apply hc.congr .rfl
    filter_upwards [hu,(P.goes.comp hp).eventually hg.push.diff] with i hi he
    exact (P.commute hi he).symm
  exact ht.reconstruct ha P.join (hu.mono fun _ hi => P.derivative _ hi)

end Hilbert16.Insertion.GraphLift

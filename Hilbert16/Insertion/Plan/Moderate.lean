module

public import Hilbert16.Insertion.Plan.Lift

@[expose] public section

/-! # Uniform bounds on inverse lifts of augmented equation systems -/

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
namespace Inherits
variable (a : s.Inherits t g) (hb hs)
include hb hs

theorem upward_bound (hg : Tendsto g Y.box.ranges X.box.ranges)
    {j : ℕ → X.points →L[ℝ] Y.points} (hj : J.Moderate j) :
    J.Moderate (fun i => a.upward (Y.box.atHit i) (j i)) := by
  let p := Y.box.atHit
  have hsD := s.core.slope.moderate (L:=J) ((u.goes.comp hg).comp Y.box.hits)
  refine Floor.moderate_operator fun x => ?_
  let e i := a.rows.symm (fderiv ℝ s.F (u.p (g (p i))) x.1,x.2)
  let n i := t.normal (p i) (e i)
  have he : J.Moderate e := (Floor.moderate_const a.rows.symm.toContinuousLinearMap).apply
    ((hsD.apply (Floor.moderate_const x.1)).prodMk (Floor.moderate_const x.2))
  have hn : J.Moderate n :=
    (Floor.moderate_const (ContinuousLinearMap.inr ℝ (Insertion.X Y.system.f) v.W.Ord)).apply
      ((t.moderate hb hs).apply he)
  have hc := (Floor.moderate_const x.1).add ((Floor.moderate_const a.drop).apply hn).neg
  have ht := hj.apply ((Floor.moderate_const (recoverD u)).apply hc)
  refine (((v.moderateD hb hs).apply ht).add hn).congr (.of_forall fun i => ?_)
  change fderiv ℝ v.p _ (j i (recoverD u (x.1 + - a.drop (n i)))) + n i =
    fderiv ℝ v.p _ (j i (recoverD u (x.1 - a.drop (n i)))) + n i
  rw [sub_eq_add_neg]

end Inherits
end Surface
end View
end Hilbert16.Insertion

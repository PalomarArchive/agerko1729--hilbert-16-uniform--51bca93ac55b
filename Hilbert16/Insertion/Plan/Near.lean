module

public import Hilbert16.Insertion.Plan.Inverse
public import Hilbert16.Insertion.Plan.Movement

@[expose] public section

/-! The exact portion of a recorded Jacobian tolerates negligible motion in a free fibre. -/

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
variable {a : RowSplit s.E} {x : ℕ → u.W.Inputs}

theorem Regular.near (h : s.Regular a) (he : Horizontal L x (u.p ∘ X.box.atHit)) :
    ∃ j : ℕ → (B.points × a.Exact) →L[ℝ] u.W.Inputs,
      L.Moderate j ∧ ∀ᶠ i in atTop,LeftInverse (j i) (s.exactMatrix a (x i)) ∧
        RightInverse (j i) (s.exactMatrix a (x i)) := by
  let A := (ContinuousLinearMap.inr ℝ B.points a.Exact).comp a.keep
  let J := ContinuousLinearMap.compL ℝ u.W.Inputs s.E (B.points × a.Exact) A
  have hm : L.Negligible (fun i => s.exactMatrix a (x i) - s.exactMatrix a (u.p (X.box.atHit i))) := by
    refine ((he.move (u.goes.comp X.box.hits) s.core.diff.slope).linear J).congr (.of_forall fun i => ?_)
    apply ContinuousLinearMap.ext
    intro z
    change (0,a.keep (fderiv ℝ s.F (x i) z - fderiv ℝ s.F (u.p (X.box.atHit i)) z)) =
      (u.W.original z,a.keep (fderiv ℝ s.F (x i) z)) - (u.W.original z,a.keep (fderiv ℝ s.F (u.p (X.box.atHit i)) z))
    exact Prod.ext (sub_self _).symm (map_sub _ _ _)
  exact ((h.control tendsto_id L.visible_r).near hm).square (h.rank s a)

end Surface
end View
end Hilbert16.Insertion

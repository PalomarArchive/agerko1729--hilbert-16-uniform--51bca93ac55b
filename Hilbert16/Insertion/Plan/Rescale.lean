module

public import Hilbert16.Insertion.Plan.RowSplit
public import Hilbert16.Insertion.Plan.Moderate

@[expose] public section

/-! # The exact augmented Jacobian survives a recorded regular change -/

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
variable {R : X.box.Change Y.box} (a : s.Inherits t R.map) (b : RowSplit s.E)

theorem regular (hb : Core B.box.ranges B.graph.state) (hs : ∀ f∈S,Core B.box.ranges f)
    (h : s.Regular b) (hr : Conditioned R L) (hj : J.Visible (L.r ∘ R.σ)) :
    t.Regular (b.extend a.rows) := by
  have h₁ := Regular.rank s b h
  have h₂ := a.rows.toLinearEquiv.finrank_eq
  have h₃ : Module.finrank ℝ Y.points = Module.finrank ℝ X.points := hr.rank_eq
  have hd : Module.finrank ℝ v.W.Inputs = Module.finrank ℝ (B.points × (b.Exact × a.More)) := by
    rw [t.rank,h₃,h₂,Module.finrank_prod (M:=s.E),← add_assoc,← s.rank,h₁]
    simp only [Module.finrank_prod,add_assoc]
  obtain ⟨k,hk,hk'⟩ := h
  obtain ⟨j,hu,hj'⟩ := hr.estimates
  let W := fun i => a.upward (Y.box.atHit i) (j i)
  let Q := (ContinuousLinearEquiv.prodAssoc ℝ B.points b.Exact a.More).symm
  let G := fun i => (W i).comp (((k (R.σ i)).prodMap (ContinuousLinearMap.id ℝ a.More)).comp Q.toContinuousLinearMap)
  have hv := a.upward_bound hb hs hr.goes (hu.transfer hj)
  have hm : J.Moderate G := Floor.moderate_operator (fun y => hv.apply
    ((((hk.pull R.inc.tendsto_atTop).transfer hj).apply (Floor.moderate_const (Q y).1)).prodMk (Floor.moderate_const (Q y).2)))
  refine ⟨G,hm,?_⟩
  filter_upwards [Y.box.hits.eventually (a.upward_spec hr.goes hr.forward.diff),R.hit,
    R.inc.tendsto_atTop.eventually hk',hj'] with i hi he hk hj
  let A := t.exactMatrix (b.extend a.rows) (v.p (Y.box.atHit i))
  have ht : RightInverse (G i) A := by
    rintro ⟨c,e,d⟩
    let z := k (R.σ i) (c,e)
    let x := W i (z,d)
    obtain ⟨hd,hw⟩ := hi _ hj.2 (z,d)
    change a.drop x = z at hd
    change a.rows (fderiv ℝ t.F (v.p _) x) = (fderiv ℝ s.F (u.p _) z,d) at hw
    rw [he] at hw
    have ha := hk.2 (c,e)
    change (u.W.original z,b.keep (fderiv ℝ s.F (u.p _) z)) = (c,e) at ha
    change (v.W.original x,b.keep (a.rows (fderiv ℝ t.F (v.p _) x)).1,(a.rows (fderiv ℝ t.F (v.p _) x)).2) = (c,e,d)
    rw [hw,← a.project.proj.original x,show a.project.proj.drop x=z from hd]
    exact congrArg (fun q : B.points × b.Exact => (q.1,q.2,d)) ha
  have hu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f:=A.toLinearMap)).mpr ht.surjective
  exact ⟨fun x => hu (ht _),ht⟩

end Inherits
end Surface
end View
end Hilbert16.Insertion

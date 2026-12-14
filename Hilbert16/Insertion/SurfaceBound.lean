module

public import Hilbert16.Insertion.WalkSurface

@[expose] public section

/-! Augment the equations on the independent inputs by
any linear choice of the output coordinates. Tangential
invertibility then gives a controlled inverse to the whole matrix. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {v : View B S X L U} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)

namespace Surface
variable (s : v.Surface) {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (q : v.W.Inputs →L[ℝ] Z) (G : ℕ → Z →L[ℝ] X.points)

def normal (z : X.points) : s.E →L[ℝ] v.W.Inputs :=
  (ContinuousLinearMap.inr ℝ _ _).comp (s.J z)

def matrix (p : v.W.Inputs) := q.prod (fderiv ℝ s.F p)

def lift (i : ℕ) : Z × s.E →L[ℝ] v.W.Inputs :=
  let z := X.box.atHit i
  let n := (s.normal z).comp (ContinuousLinearMap.snd ℝ Z s.E)
  (fderiv ℝ v.p z).comp ((G i).comp (ContinuousLinearMap.fst ℝ Z s.E - q.comp n)) + n

theorem right (hr : ∀ᶠ i in atTop, RightInverse (G i) (q.comp (fderiv ℝ v.p (X.box.atHit i)))) :
    ∀ᶠ i in atTop, RightInverse (s.lift q G i) (s.matrix q (v.p (X.box.atHit i))) := by
  filter_upwards [hr,X.box.hits.eventually s.flat,X.box.hits.eventually s.tangent] with i hr hf ht a
  let z := X.box.atHit i
  let e := s.normal z a.2
  let b := a.1 - q e
  change (q (fderiv ℝ v.p z (G i b) + e), fderiv ℝ s.F (v.p z) (fderiv ℝ v.p z (G i b) + e)) = a
  have he : q (fderiv ℝ v.p z (G i b)) = b := hr b
  rw [map_add,map_add,he,hf,zero_add]
  exact Prod.ext (sub_add_cancel _ _) (ht a.2).2

variable [FiniteDimensional ℝ Z]
include hb hs

theorem lift_moderate (h : L.Moderate G) : L.Moderate (s.lift q G) := by
  refine Floor.moderate_operator fun a => ?_
  have he : L.Moderate (fun i => s.normal (X.box.atHit i) a.2) :=
    (Floor.moderate_const (ContinuousLinearMap.inr ℝ (Insertion.X X.system.f) v.W.Ord)).apply
      ((s.moderate hb hs).apply (Floor.moderate_const a.2))
  have hd := (Floor.moderate_const a.1).add ((Floor.moderate_const q).apply he).neg
  have hi := ((v.moderateD hb hs).apply (h.apply hd)).add he
  refine hi.congr (Eventually.of_forall fun i => ?_)
  change _ = fderiv ℝ v.p _ (G i (a.1 - q _)) + _
  rw [sub_eq_add_neg]; rfl

theorem estimates (h : L.Moderate G)
    (eq : Module.finrank ℝ X.points = Module.finrank ℝ Z)
    (hr : ∀ᶠ i in atTop, RightInverse (G i) (q.comp (fderiv ℝ v.p (X.box.atHit i)))) :
    L.Moderate (s.lift q G) ∧ ∀ᶠ i in atTop,
      LeftInverse (s.lift q G i) (s.matrix q (v.p (X.box.atHit i))) ∧
      RightInverse (s.lift q G i) (s.matrix q (v.p (X.box.atHit i))) := by
  refine ⟨s.lift_moderate hb hs q G h,?_⟩
  have hd : Module.finrank ℝ v.W.Inputs = Module.finrank ℝ (Z × s.E) := by rw [s.rank,eq,Module.finrank_prod]
  filter_upwards [s.right q G hr] with i hi
  have hu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (s.matrix q (v.p (X.box.atHit i))).toLinearMap)).mpr hi.surjective
  exact ⟨fun x => hu (hi _),hi⟩

end Surface

end View
end Hilbert16.Insertion

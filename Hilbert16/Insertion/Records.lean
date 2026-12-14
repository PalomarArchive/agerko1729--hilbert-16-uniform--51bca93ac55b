module

public import Hilbert16.Insertion.SolveSlope

@[expose] public section

/-!
# First-order records for dimension-preserving changes

Composition preserves the power bound on the inverse at
the anchors. A whole-region bound controls the forward
derivative. Additional re-expansion data may be conjoined
with this record.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {B D E : Box} {L : HitFloor}

structure Conditioned (R : B.Change D) (L : HitFloor) : Prop where
  rank_eq : rank D = rank B
  goes : Tendsto R.map D.ranges B.ranges
  free : ∃ A : D.X →L[ℝ] B.X, ∀ z, (R.map z).1 = A z.1
  analytic : ∀ᶠ z in D.ranges, AnalyticAt ℝ R.map z
  forward : BoundedSlope D.ranges R.map
  inverse : Controls (L.pull R.inc.tendsto_atTop) (fderiv ℝ R.map ∘ D.atHit) (fun _ => ContinuousLinearMap.id ℝ _)

namespace Conditioned
variable {R : B.Change D} {S : D.Change E}

theorem subseq (B : Box) (σ : ℕ → ℕ) (hs : StrictMono σ) (L : HitFloor) :
    Conditioned (Change.subseq B σ hs) L := by
  let I := ContinuousLinearMap.id ℝ (B.X × B.Y)
  refine ⟨rfl,tendsto_id,⟨ContinuousLinearMap.id ℝ _,fun _ => rfl⟩,Eventually.of_forall fun _ => analyticAt_id,
    BoundedSlope.linear I,?_⟩
  refine (Controls.refl (fun _ : ℕ => I)).congr ?_ .rfl
  exact Eventually.of_forall fun _ => (hasFDerivAt_id _).fderiv.symm

theorem compose (h : Conditioned R L) (k : Conditioned S (L.pull R.inc.tendsto_atTop)) :
    Conditioned (R.compose S) L := by
  obtain ⟨r,hr⟩ := h.free
  obtain ⟨s,hs⟩ := k.free
  refine ⟨k.rank_eq.trans h.rank_eq,h.goes.comp k.goes,⟨r.comp s,?_⟩,?_,h.forward.comp k.forward k.goes,?_⟩
  · exact fun z => (hr _).trans (congrArg r (hs z))
  · filter_upwards [k.goes.eventually h.analytic,k.analytic] with z ha hb
    exact ha.comp hb
  let J := fderiv ℝ S.map ∘ E.atHit
  have he := (h.inverse.pull S.inc.tendsto_atTop).pre J
  refine (he.trans k.inverse).congr ?_ .rfl
  filter_upwards [S.hit,E.hits.eventually k.analytic,(k.goes.comp E.hits).eventually h.analytic] with i hi hc ha
  change (fderiv ℝ R.map (D.atHit (S.σ i))).comp (J i) = fderiv ℝ (R.map ∘ S.map) (E.atHit i)
  rw [← hi]
  change AnalyticAt ℝ R.map (S.map (E.atHit i)) at ha
  exact (ha.differentiableAt.hasFDerivAt.comp _ hc.differentiableAt.hasFDerivAt).fderiv.symm

def records : Elimination.Records where
  holds _ _ := Conditioned
  sub B := subseq B.box
  compose _ _ _ _ _ _ := compose

theorem regular (h : Conditioned R L) : ∀ᶠ i in atTop, Bijective (fderiv ℝ R.map (D.atHit i)) := by
  filter_upwards [h.inverse.injective] with i hi
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.rank_eq
    (f := (fderiv ℝ R.map (D.atHit i)).toLinearMap)).mp hi⟩

theorem estimates (h : Conditioned R L) :
    ∃ J : ℕ → (B.X × B.Y) →L[ℝ] D.X × D.Y,
      (L.pull R.inc.tendsto_atTop).Moderate J ∧ ∀ᶠ i in atTop,
        LeftInverse (J i) (fderiv ℝ R.map (D.atHit i)) ∧ RightInverse (J i) (fderiv ℝ R.map (D.atHit i)) := by
  classical
  let f := fderiv ℝ R.map ∘ D.atHit
  let J := fun i => if h : Bijective (f i) then
    (LinearEquiv.ofBijective (f i).toLinearMap h).symm.toContinuousLinearEquiv.toContinuousLinearMap else 0
  have he : ∀ᶠ i in atTop, LeftInverse (J i) (f i) ∧ RightInverse (J i) (f i) := by
    filter_upwards [h.regular] with i hi
    change Bijective (f i) at hi
    simp only [J,dite_eq_left hi]
    let e := LinearEquiv.ofBijective (f i).toLinearMap hi
    exact ⟨e.symm_apply_apply,e.apply_symm_apply⟩
  exact ⟨J,h.inverse.inverse (he.mono fun _ h => h.2),he⟩

end Conditioned

theorem GraphSolution.valid {α : Type} {M : System α} {G : StateGraph M B} {P : GraphLift G (Reexpansion.clock L)}
    {A : B.Axis} {F : B.Scalar} (V : GraphSolution P A F) (hg : G.Tame) (hf : BoundedSlope B.ranges F) :
    Conditioned.records.Valid G.chart V.H.chart V.change F :=
  ⟨V.compatible,fun U hv => ⟨P.solved_rank A,V.goes,⟨P.fst,fun _ => rfl⟩,V.analytic,
    V.forward hg hf,V.inverse_bound hg hf U hv⟩⟩

end Hilbert16.Insertion

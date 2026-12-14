module

public import Hilbert16.Insertion.Calculated

@[expose] public section

/-! To differentiate a pulled-back ambient leaf, record just the
components of the derivative of the map back to the larger
space. Free variables themselves can be unbounded. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Cleared
open Elimination Box Flags
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {D : Chart} {L : HitFloor} {R : Subring (X → ℝ)} {p : D.box.X × D.box.Y → X}

def velocity (p : D.box.X × D.box.Y → X) (a : X →L[ℝ] ℝ) (v : D.box.X × D.box.Y) : D.Scalar :=
  fun z => a (fderiv ℝ p z v)

structure ChartTrace (R : Subring (X → ℝ)) (D : Chart) (L : HitFloor)
    (p : D.box.X × D.box.Y → X) : Prop where
  analytic : ∀ᶠ z in D.box.nearby, AnalyticAt ℝ p z
  coordinates : ∀ a v, Cleared R L p (velocity p a v)

namespace ChartTrace
variable (h : ChartTrace R D L p)
include h

theorem model (hc : ∀ c, (fun _ => c) ∈ R)
    (ha : ∀ f ∈ R, ∀ᶠ z in D.box.nearby, AnalyticAt ℝ f (p z))
    (hd : ∀ f ∈ R, ∀ v, Scales.diff f v ∈ R) : Model R D L p := by
  refine ⟨hc,fun f hf => ((ha _ hf).and h.analytic).mono fun _ ht => ht.1.comp ht.2,?_⟩
  intro v f hf
  let b := Module.finBasis ℝ X
  let a := fun i => (b.coord i).toContinuousLinearMap
  let q := fun i => velocity p (a i) v * (Scales.diff f (b i) ∘ p)
  have hm : Cleared R L p (∑ i, q i) := (ring R L p).sum_mem fun i _ =>
    (h.coordinates _ _).mul (from_base (hd _ hf (b i)))
  refine hm.congr ?_
  filter_upwards [ha f hf,h.analytic] with z hz hu
  rw [Scales.diff,fderiv_comp z hz.differentiableAt hu.differentiableAt,ContinuousLinearMap.comp_apply,Finset.sum_apply]
  change (∑ i, b.repr (fderiv ℝ p z v) i • fderiv ℝ f (p z) (b i)) = _
  simp only [← map_smul,← map_sum,b.sum_repr]

omit h [FiniteDimensional ℝ X]
theorem initial (hc : ∀ c, (fun _ => c) ∈ R) (q : D.box.X × D.box.Y →L[ℝ] X) :
    ChartTrace R D L q := by
  refine ⟨Eventually.of_forall q.analyticAt,fun a v => ?_⟩
  refine (from_base (p := q) (hc (a (q v)))).congr (Eventually.of_forall fun z => ?_)
  simp [velocity]

end ChartTrace
end Hilbert16.Insertion.Cleared

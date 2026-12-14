module

public import Hilbert16.Insertion.Certificate.Model
public import Hilbert16.Insertion.RawTerm

@[expose] public section

/-! # Signed denominators from the coordinate derivatives of a graph -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Certified
open Elimination Box Flags
open Cleared (velocity)
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {K : GraphRules} {D : Chart} {L : HitFloor} {R : Subring (X → ℝ)} {p : D.box.X × D.box.Y → X}

structure Trace (K : GraphRules) (R : Subring (X → ℝ)) (D : Chart) (L : HitFloor)
    (p : D.box.X × D.box.Y → X) : Prop where
  analytic : ∀ᶠ z in D.box.nearby, AnalyticAt ℝ p z
  coordinates : ∀ a v, Certified K R L p (velocity p a v)

namespace Trace
variable (h : Trace K R D L p)
include h

omit [FiniteDimensional ℝ X] in
theorem cleared : Cleared.ChartTrace R D L p :=
  ⟨h.analytic,fun a v => (h.coordinates a v).cleared⟩

theorem model (hc : ∀ c, (fun _ => c) ∈ R)
    (ha : ∀ f ∈ R, ∀ᶠ z in D.box.nearby, AnalyticAt ℝ f (p z))
    (hd : ∀ f ∈ R, ∀ v, Scales.diff f v ∈ R) : Model K R D L p := by
  refine ⟨hc,fun f hf => ((ha _ hf).and h.analytic).mono fun _ ht => ht.1.comp ht.2,?_⟩
  intro v f hf
  let b := Module.finBasis ℝ X
  let a := fun i => (b.coord i).toContinuousLinearMap
  let q := fun i => velocity p (a i) v * (Scales.diff f (b i) ∘ p)
  have hm : Certified K R L p (∑ i, q i) := (ring K R L p).sum_mem fun i _ =>
    (h.coordinates _ _).mul (from_base (hd _ hf (b i)))
  refine hm.congr ?_
  filter_upwards [ha f hf,h.analytic] with z hz hu
  rw [Scales.diff,fderiv_comp z hz.differentiableAt hu.differentiableAt,ContinuousLinearMap.comp_apply,Finset.sum_apply]
  change (∑ i, b.repr (fderiv ℝ p z v) i • fderiv ℝ f (p z) (b i)) = _
  simp only [← map_smul,← map_sum,b.sum_repr]

omit h [FiniteDimensional ℝ X]
theorem initial (hc : ∀ c, (fun _ => c) ∈ R) (q : D.box.X × D.box.Y →L[ℝ] X) :
    Trace K R D L q := by
  refine ⟨Eventually.of_forall q.analyticAt,fun a v => ?_⟩
  refine (from_base (p := q) (hc (a (q v)))).congr (Eventually.of_forall fun z => ?_)
  simp [velocity]

end Trace

theorem Trace.raw {S : Set (X → ℝ)} (ht : Trace K (RawTerm.ring S) D L p)
    {l : Filter X} (hp : Tendsto p D.box.ranges l) (hi : ∀ f ∈ S,Core l f) :
    Model K (RawTerm.ring S) D L p := by
  refine ht.model (fun c => RawTerm.const c) ?_ (fun _ h v => RawTerm.diff h v)
  intro u hu
  apply eventually_bind.mpr
  filter_upwards [hp.eventually (RawTerm.core hu hi).analytic,ht.analytic.filter_mono D.box.ranges_le_nearby] with z hy hx
  exact hx.continuousAt.eventually hy.eventually_analyticAt

end Hilbert16.Insertion.Certified

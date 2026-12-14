module

public import Hilbert16.Insertion.JetTest.Regular
public import Hilbert16.Insertion.JetTest.Drop

@[expose] public section

/-! All ordinary jets of the normalized Taylor error vanish. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}

lemma trial_target (z : D.X × D.Y) : (trial R).goal z = F (R.project z) := by
  rw [Reexpansion.Segment.target]
  change (F ∘ realize C) (axis R z + height R z • (0,1)) = (F ∘ realize C) (R.forward z)
  simp [axis,height]

lemma trial_tower (j : ℕ) : (trial R).derivative j = (reverse (F ∘ realize C)).derivative j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Reexpansion.Segment.derivative,Reexpansion.Segment.derivative,ih]; rfl

namespace Regular
variable {R} (h : Regular R U)
include h
variable (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F)
include hk hf

lemma within : ∀ᶠ i in atTop,∀ᶠ z in 𝓝 (D.atHit i),
    axis R z ∈ C.chart.U ∧ AnalyticAt ℝ (pivot C) (realize C (axis R z)) ∧
      AnalyticAt ℝ F (realize C (axis R z)) := by
  have ht := (realize_limit C).comp (axis_limit R)
  filter_upwards [h.centre,(axis_limit R).eventually C.chart.large,ht.eventually hk.analytic,ht.eventually hf.analytic]
    with i ha hi hp hq
  have he := ((realize_analytic C hi).comp_of_eq ha rfl).continuousAt
  exact (ha.continuousAt.eventually (C.chart.box.openSet.eventually_mem hi)).and
    (he.eventually (hp.eventually_analyticAt.and hq.eventually_analyticAt))

lemma remainder_eq : Germ D
    (((trial R).goal-(trial R).approximation (m+1))*(R.width⁻¹)^m) (R.field-model R) := by
  filter_upwards [h.within hk hf,R.unit] with i hi hu
  filter_upwards [hi,hu] with z hz hw
  let c := fun j => iterate C F j (realize C (axis R z))
  have ha : (trial R).approximation (m+1) z = table m c (height R z) := by
    rw [Reexpansion.Segment.coefficients,table]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [trial_tower]
    change ((height R z)^j/_) * (reverse (F ∘ realize C)).derivative j (axis R z)=_
    rw [derivative_tower C j hz.1 hz.2.1 hz.2.2]; unfold c; ring
  have he : table m c (height R z) / R.width z^m = model R z := by
    rw [show height R z = R.width z*argument R z from (mul_div_cancel₀ _ hw).symm,scaled _ _ _ _ hw]
    rfl
  change ((trial R).goal z-(trial R).approximation (m+1) z)*(R.width z)⁻¹^m=R.field z-model R z
  rw [ha,inv_pow,← div_eq_mul_inv,sub_div,he,trial_target]; rfl

theorem error : D.JetZero (R.field-model R) := by
  apply jet_decay h.time one_pos
  intro k
  have hp := Reexpansion.power h.time (h.inv k) m
  have he := (h.estimate hk hf (m+1) k).bilin hp h.time (ContinuousLinearMap.mul ℝ ℝ)
  rw [show ((↑(m+1):ℝ)+m*(-1))=1 by push_cast; ring] at he
  exact he.congr (h.remainder_eq hk hf)

theorem compared (hc : ∀ j≤m,Controlled D (divided R j)) (hu : Controlled D (argument R)) : Compared R :=
  ⟨hc,hu,h.error hk hf⟩

end Regular
end Hilbert16.Insertion.JetTest


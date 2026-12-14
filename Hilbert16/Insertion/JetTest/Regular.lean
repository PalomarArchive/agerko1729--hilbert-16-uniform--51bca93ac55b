module

public import Hilbert16.Insertion.JetTest.Motion
public import Hilbert16.Insertion.JetTest.Ordinary

@[expose] public section

/-! Quantitative conditions on the rescaled coordinate map. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}

def axis (z : D.X × D.Y) := ((R.forward z).1,(0:ℝ))
def height (z : D.X × D.Y) := (R.forward z).2
def trial : Reexpansion.Segment (D.X × D.Y) ((B.X × A.E) × ℝ) ℝ :=
  ⟨axis R,height R,(0,1),F ∘ realize C⟩

lemma trial_eq (t : ℝ) (z : D.X × D.Y) :
    (trial R).path (t,z) = ((R.forward z).1,t*height R z) := by
  simp [trial,Reexpansion.Segment.path,axis]

lemma axis_limit : Tendsto (axis R ∘ D.atHit) atTop (A.rest.ranges ×ˢ 𝓝 0) :=
  (large R).prodMk tendsto_const_nhds

lemma trial_limit : Tendsto ((trial R).path ∘ sample D.atHit) (zone atTop) (A.rest.ranges ×ˢ 𝓝 0) := by
  have hh : Tendsto (height R ∘ D.atHit) atTop (𝓝 0) :=
    ((A.w_limit C).comp R.inc.tendsto_atTop).congr' (R.hit.mono fun _ hi => (congrArg Prod.snd hi).symm)
  have ht : Tendsto (fun p : ℕ × ℝ => p.2 * height R (D.atHit p.1)) (zone atTop) (𝓝 0) := by
    have hz : Tendsto (fun p : ℕ × ℝ => height R (D.atHit p.1)) (zone atTop) (𝓝 0) := hh.comp tendsto_fst
    refine squeeze_zero_norm' ?_ (by simpa using hz.norm)
    filter_upwards [tendsto_snd.eventually (mem_principal_self (Icc (0:ℝ) 1))] with p hp
    rw [norm_mul,Real.norm_of_nonneg hp.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.2
  exact (((large R).comp tendsto_fst).prodMk ht).congr' (.of_forall fun p => (trial_eq R p.2 _).symm)

structure Regular (U : ℕ → ℝ) : Prop where
  time : Tendsto U atTop atTop
  analytic : ∀ᶠ i in atTop,AnalyticAt ℝ R.forward (D.atHit i)
  smooth : Smooth D R.width
  speed : Rates atTop U D.atHit 0 (fderiv ℝ R.forward)
  size : Rates atTop U D.atHit 1 R.width
  inv : Rates atTop U D.atHit (-1) R.width⁻¹
  ratio : Rates atTop U D.atHit 0 (argument R)

namespace Regular
variable {R} (h : Regular R U)
include h

lemma motion : Motion atTop U D.atHit R.forward :=
  ⟨h.analytic.mono fun _ hi => hi.eventually_analyticAt.mono fun _ he => he.differentiableAt,h.speed⟩

lemma base : Motion atTop U D.atHit (axis R) :=
  h.motion.post (Y:=(B.X × A.E) × ℝ) h.time ((ContinuousLinearMap.fst ℝ (B.X × A.E) ℝ).prod 0)

lemma centre : ∀ᶠ i in atTop,AnalyticAt ℝ (axis R) (D.atHit i) :=
  h.analytic.mono (fun _ hi => (analyticAt_fst.comp hi).prod analyticAt_const)

lemma pivot_rate : Rates atTop U D.atHit 1 (height R) := by
  intro k
  have ht := (h.ratio k).bilin (h.size k) h.time (ContinuousLinearMap.mul ℝ ℝ)
  rw [zero_add] at ht
  exact ht.congr (R.unit.mono fun i hi => hi.mono fun z hz => div_mul_cancel₀ _ hz)

lemma valid (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F) :
    ∀ᶠ i in zone atTop,(trial R).Valid (sample D.atHit i) := by
  filter_upwards [tendsto_fst.eventually h.centre,tendsto_fst.eventually h.analytic,
    (trial_limit R).eventually (Core.realize C hk hf).analytic] with i hi hj he
  exact ⟨hi,analyticAt_snd.comp hj,he⟩

theorem estimate (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F) (N : ℕ) :
    Rates atTop U D.atHit N ((trial R).goal-(trial R).approximation N) := by
  intro k
  let S := trial R
  have hh := path_motion S h.time h.base (fun j => (h.pivot_rate j).weaken zero_le_one)
  have hu : Tendsto (U ∘ Prod.fst) (zone atTop) atTop := h.time.comp tendsto_fst
  have hp : Bounds atTop U D.atHit k 0 (S.derivative N ∘ S.path) :=
    rate_comp hu hh.near (hh.speed k) (Core.tower (S:=S) (Core.realize C hk hf) (trial_limit R) hu N)
  have ht := Reexpansion.Segment.estimate (h.valid hk hf) h.time (constantAlong_bound h.time (h.pivot_rate k))
    le_rfl hp
  simpa only [mul_one,add_zero,mul_zero,sub_zero] using ht

end Regular
end Hilbert16.Insertion.JetTest


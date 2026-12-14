module

public import Hilbert16.Elimination.Calibrated
public import Hilbert16.Elimination.Inverse

@[expose] public section

/-!
# Calibration moves the inputs (§§8.3, 8.89)

A fixed forward map may initially hit only approximately.
Newton correction in shrinking balls changes the anchor
sequence and preserves the limit of the ordinary coordinates.
-/

noncomputable section
open Function Filter Set Metric Topology
namespace Hilbert16.Elimination.Box

structure Correction (D : Box) where
  q : ℕ → D.X × D.Y
  small : Tendsto (fun i => dist (D.atHit i) (q i)) atTop (𝓝 0)

variable {D : Box}

theorem Correction.ordinary (H : Correction D) : Tendsto (fun i => (H.q i).2) atTop (𝓝 D.b) := by
  apply D.hy.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) H.small
  rw [Prod.dist_eq]
  exact le_max_right _ _

abbrev Correction.box (H : Correction D) : Box :=
  { D with
    x := Prod.fst ∘ H.q
    y := Prod.snd ∘ H.q
    free := map (Prod.fst ∘ H.q) atTop
    hx := tendsto_map
    hy := H.ordinary }

namespace Axis
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}

/-- A single map with numerical comparison data at the
uncorrected hits. J identifies two spaces of equal total dimension. -/
structure Approximate (C : A.Contacts F m) (D : Box) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  J : ((B.X × A.E) × ℝ) ≃L[ℝ] (D.X × D.Y)
  forward : D.X × D.Y → (B.X × A.E) × ℝ
  width : D.Scalar
  radius : ℕ → ℝ
  inverse : ℕ → (D.X × D.Y) →L[ℝ] (D.X × D.Y)
  small : Tendsto radius atTop (𝓝 0)
  ball : ∀ᶠ i in atTop, Newton (J ∘ forward) (inverse i) (D.atHit i) (radius i)
  defect : ∀ᶠ i in atTop,
    ‖inverse i (J (A.rest.atHit (σ i),A.w F m (σ i)) - J (forward (D.atHit i)))‖ < radius i/2
  unit : ∀ᶠ i in atTop, ∀ q ∈ Metric.ball (D.atHit i) (radius i), width q ≠ 0

namespace Approximate
variable (R : Approximate C D)

def goal (i) := (A.rest.atHit (R.σ i),A.w F m (R.σ i))
def cost (i) := ‖R.inverse i (R.J (R.goal i) - R.J (R.forward (D.atHit i)))‖

def Calibrates (H : Correction D) : Prop :=
  ∀ᶠ i in atTop, H.q i ∈ Metric.ball (D.atHit i) (R.radius i) ∧
    R.forward (H.q i) = R.goal i ∧ dist (H.q i) (D.atHit i) ≤ 2 * R.cost i

theorem correct : ∃ H, R.Calibrates H := by
  classical
  let S := fun i q => q ∈ Metric.ball (D.atHit i) (R.radius i) ∧
    R.forward q = R.goal i ∧ dist q (D.atHit i) ≤ 2 * R.cost i
  have h : ∀ᶠ i in atTop, ∃ q, S i q := by
    filter_upwards [R.ball,R.defect] with i hi hd
    obtain ⟨u,hu,he,ht⟩ := hi.solve (p := R.J (R.goal i)) hd
    exact ⟨u,hu,R.J.injective he,ht⟩
  let q := fun i => Classical.epsilon (S i)
  have hq : ∀ᶠ i in atTop, S i (q i) := h.mono fun _ hi => Classical.epsilon_spec hi
  have ht : Tendsto (fun i => dist (D.atHit i) (q i)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ R.small
    filter_upwards [hq] with i hi
    rw [dist_comm]
    exact hi.1.le
  exact ⟨⟨q,ht⟩,hq⟩

/-- The equation and width are unchanged. Local uniqueness comes
from injectivity on the whole uncorrected ball. -/
def lift {H : Correction D} (h : R.Calibrates H) : Calibrated C H.box where
  σ := R.σ
  inc := R.inc
  forward := R.forward
  width := R.width
  hit := h.mono fun _ hi => hi.2.1
  continuous := by
    filter_upwards [h,R.ball] with i hi hb
    have ht := (hb.diff _ (ball_subset_closedBall hi.1)).continuousAt
    have hh := R.J.symm.continuous.continuousAt.comp ht
    change ContinuousAt R.forward (H.q i)
    simpa only [comp_def,ContinuousLinearEquiv.symm_apply_apply] using hh
  unit := by
    filter_upwards [h,R.unit] with i hi hu
    exact (isOpen_ball.eventually_mem hi.1).mono hu
  unique := by
    filter_upwards [h,R.ball] with i hi hb
    filter_upwards [isOpen_ball.eventually_mem hi.1] with q hq he
    exact hb.injOn (ball_subset_closedBall hq) (ball_subset_closedBall hi.1) (congrArg R.J he)

end Approximate
end Axis
end Hilbert16.Elimination.Box

module

public import Hilbert16.Insertion.JetTest.Error

@[expose] public section

/-! Simplifications of the argument and the missing centre coefficient. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}

variable {E : D.Axis} {u : D.Scalar} {c : ℝ}

lemma transverse_rate (hu : Transverse E u) (ht : Tendsto U atTop atTop) : Rates atTop U D.atHit 0 u := by
  have ha : AnalyticAt ℝ (coord E) D.b := hu.ordinary.analytic
  have he : Core (𝓝 D.b) (coord E) := by
    refine ⟨ha.eventually_analyticAt,fun j => ?_⟩
    have hh : ContinuousAt (iteratedFDeriv ℝ j (coord E)) D.b := ha.contDiffAt.continuousAt_iteratedFDeriv le_rfl
    exact ⟨_,hh.tendsto.norm.eventually (eventually_le_nhds (lt_add_one _))⟩
  have hv : Core D.ranges (coord E ∘ Prod.snd) := he.pre (ContinuousLinearMap.snd ℝ D.X D.Y) tendsto_snd
  exact fun _ => (hv.rate D.hits ht).congr (hu.mono fun _ hi => hi.symm)

lemma constant_rate (hu : Germ D u (fun _ => c)) (ht : Tendsto U atTop atTop) : Rates atTop U D.atHit 0 u :=
  fun _ => (JetRate.const ht c).congr (hu.mono fun _ hi => hi.symm)

lemma ratio_eq {v : D.Scalar} (he : Germ D (height R) (R.width*v)) : Germ D (argument R) v := by
  filter_upwards [he,R.unit] with i hi hu
  filter_upwards [hi,hu] with z hz hw
  change height R z / R.width z=v z
  rw [hz,Pi.mul_apply,mul_div_cancel_left₀ _ hw]

lemma Regular.small {R : Axis.Calibrated C D} (h : Regular R U) : Tendsto (scale R) atTop (𝓝 0) :=
  rate_zero (h.size 0).value h.time one_pos

end Hilbert16.Insertion.JetTest


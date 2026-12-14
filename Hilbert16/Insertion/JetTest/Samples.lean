module

public import Hilbert16.Insertion.JetTest.Absolute
public import Hilbert16.Insertion.JetTest.Argument

@[expose] public section

/-! Moving samples on the calibrated chart and unperturbed values
of the derivative coefficients. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}

namespace Regular
variable {R} (h : Regular R U)
include h

lemma smooth_absolute (j : ℕ) : Smooth D (absolute R j) := by
  have ht := (large R).prodMk (C.base_limit.comp (large R))
  filter_upwards [ht.eventually C.analytic,h.centre,h.analytic,(axis_limit R).eventually C.chart.large,h.smooth,unit R]
    with i hf ha hv hw hr hn
  have hy := (C.chart.box.analytic_root _ hw).comp_of_eq ha rfl
  exact ((analytic_vertical hf j).comp_of_eq ((analyticAt_fst.comp hv).prod hy) rfl).div (hr.pow _) (pow_ne_zero _ hn)

lemma absent {L : Set D.Axis} : Fixed L (absolute R (m-1)) := by
  refine (Fixed.const 0).congr ?_
  filter_upwards [h.centre,(axis_limit R).eventually C.chart.large] with i hi hu
  filter_upwards [hi.continuousAt.eventually (C.chart.box.openSet.eventually_mem hu)] with z hz
  have hh : C.coeff (R.forward z).1 (m-1) = 0 := C.chart.apply_restore hz
  simp only [absolute,hh,zero_div]

lemma coefficients {L : Set D.Axis} (hl : ∀ j<m-1,Fixed L (absolute R j)) (hm : Fixed L (absolute R m)) :
    ∀ j≤m,Fixed L (absolute R j) := by
  intro j hj
  rcases lt_trichotomy j (m-1) with h₁|h₁|h₁
  · exact hl j h₁
  · rw [h₁]; exact h.absent
  rw [show j=m by omega]; exact hm

end Regular

variable {u v : D.Scalar} {x : ℕ → D.X × D.Y} {G : D.Y → ℝ}

lemma ordinary_of_jets (hu : Smooth D u) (hG : AnalyticAt ℝ G D.b) (ht : Tendsto U atTop atTop)
    (hx : ∀ k a,Tendsto (fun i => axial v k (0,a) (x i)) atTop (𝓝 (axial G k a D.b)))
    (he : ∀ k,∃ b>0,Implicit.Jets atTop U b D.atHit x k u v) :
    Ordinary D u G := by
  refine ⟨hu,hG,fun k a => ?_⟩
  obtain ⟨b,hb,he⟩ := he k
  have hh := rate_zero (axial_gap he ht (0,a)) ht hb
  have hd := hh.add (hx k a)
  simp only [sub_add_cancel,zero_add] at hd
  exact hd.congr' (.of_forall fun i => (sample_full _ _ _ _).symm)

end Hilbert16.Insertion.JetTest


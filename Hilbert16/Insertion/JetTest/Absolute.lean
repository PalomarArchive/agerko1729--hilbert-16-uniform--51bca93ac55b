module

public import Hilbert16.Insertion.JetTest.Correction
public import Hilbert16.Insertion.JetTest.Operation

@[expose] public section

/-! The absolute-time version of the multiplicity and dominant tests. -/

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
variable (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F) {L : Set D.Axis}
include hk hf

lemma fixed_correction (hm : Fixed L (absolute R m)) {j : ℕ} (hj : 0<j) : Fixed L (correction R j) := by
  by_cases he : j=1
  · subst j; exact (hm.inverse (top_limit R) C.nonzero).congr (h.first hk hf)
  exact .null (h.smooth_correction hk j) (h.higher hk (by omega))

theorem fixed (hm : ∀ j≤m,Fixed L (absolute R j)) {j : ℕ} (hj : j≤m) : Fixed L (divided R j) := by
  have hh : Fixed L (expression R j) :=
    Fixed.sum _ fun p _ => (hm _ (p.length_le.trans hj)).mul
      (Fixed.prod _ fun i _ => h.fixed_correction hk hf (hm _ le_rfl) (p.partSize_pos i))
  exact hh.congr (h.chain hk hf hj)

theorem comparison (hm : ∀ j≤m,Controlled D (absolute R j)) (hu : Controlled D (argument R)) : Compared R :=
  h.compared hk hf (fun _ hj => (h.fixed hk hf (fun j he => Fixed.of_bound (hm j he)) hj).toControlled) hu

end Regular
end Hilbert16.Insertion.JetTest

namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
    {D : Chart} {E : D.box.Axis} {K : GraphRules} {R : Axis.Calibrated C D.box}
variable {U : ℕ → ℝ}

namespace Regular
variable (h : Regular R U) (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F) (s : K.Signed D R.field)
  (hb : ∀ j≤m,Controlled D.box (absolute R j))
include h hk hf s hb

theorem stable {v : ℝ} (hu : Controlled D.box (argument R)) (hv : v≠0)
    (ht : Tendsto (D.values (argument R)) atTop (𝓝 v)) (hm : Tendsto (mass R) atTop (𝓝 0)) :
    D.box.Stable R.field :=
  (h.comparison hk hf hb hu).stable s hv ht hm

theorem smaller (hi : ∀ j≤m,Independent E (absolute R j)) (hu : Transverse E (argument R))
    (hr : Tendsto (scale R) atTop (𝓝 0)) {a b : ℝ} (ha : 0 < a)
    (hm : ∀ᶠ i in atTop,a ≤ mass R i ∧ mass R i ≤ b) :
    ∃ g k,k<m ∧ D.box.Limits R.field g ∧ E.Order g k := by
  refine (h.comparison hk hf hb hu.ordinary.controlled).smaller s hk hf ?_ hu hr ha hm
  intro j hj
  exact (h.fixed hk hf (fun i he => Fixed.of_pure (hb i he) (hi i he)) hj).independent E (by simp)

end Regular
end Hilbert16.Insertion.JetTest


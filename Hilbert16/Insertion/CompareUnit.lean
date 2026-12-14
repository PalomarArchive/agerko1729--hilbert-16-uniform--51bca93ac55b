module

public import Hilbert16.Insertion.AdjustedWeights

@[expose] public section

/-! Replace a rebuilt normalising divisor by the actual one
using the relative comparison at all jet orders. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {x y : ℕ → V} {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
  {a : ℝ} {f g u v : V → ℝ}

include hu in
theorem compare_unit (h : JetTest.Rates atTop U y 1 (v/u - 1)) (k : ℕ) :
    Implicit.Jets atTop U 1 x y k (fun _ => (1:ℝ)) (v/u) := by
  have h₁ := jets_symm ((h k).jets zero_le_one)
  have h₂ := h₁.add (Implicit.Jets.const hu (1:ℝ)) hu
  have h₃ : Implicit.Jets atTop U 1 y y k (fun _ => (1:ℝ)) (v/u) :=
    h₂.congr (.of_forall fun _ => .of_forall fun _ => zero_add _) (.of_forall fun _ => .of_forall fun _ => sub_add_cancel _ _)
  exact jets_trans (Implicit.Jets.const hu _) h₃ hu

include hu in
theorem switch_divisor (ha : 0 < a)
    (hr : ∀ k, Implicit.Jets atTop U a x y k (fun _ => (1:ℝ)) (v/u))
    {k : ℕ} (hj : Implicit.Jets atTop U a x y k f (g/v)) :
    Implicit.Jets atTop U a x y k f (g/u) := by
  have hh := rate_zero (jets_symm (hr 0)).value.diff hu ha
  have h : Tendsto ((v/u) ∘ y) atTop (𝓝 1) := by
    simpa only [comp_apply,sub_add_cancel,zero_add,comp_def] using hh.add_const 1
  refine (hj.bilin (hr k) hu (ContinuousLinearMap.mul ℝ ℝ)).congr
    (.of_forall fun _ => .of_forall fun _ => mul_one _) ?_
  filter_upwards [(hr 1).2.2.1,h.eventually_ne one_ne_zero] with i hd hi
  filter_upwards [hd.self_of_nhds.continuousAt.tendsto.eventually_ne hi] with z hz
  change g z / v z * (v z / u z) = g z / u z
  have hn := div_ne_zero_iff.mp hz
  field_simp [hn.1,hn.2]

theorem IntervalPower.visible {N : HitFloor} {r : ℕ} {v : ℕ → ℝ} (h : IntervalPower N r v) : N.Visible v :=
  ⟨r,1,one_pos,h.mono fun _ hi => (one_mul _).le.trans (hi.1.trans (le_abs_self _))⟩

theorem IntervalPower.pow {N : HitFloor} {r : ℕ} {v : ℕ → ℝ} (h : IntervalPower N r v) (n : ℕ) :
    IntervalPower N (r*n) (v^n) := by
  filter_upwards [h,N.pos] with i hi hs
  rw [pow_mul,Pi.pow_apply]
  have h₁ := pow_nonneg hs.le r
  exact ⟨pow_le_pow_left₀ h₁ hi.1 _,pow_le_one₀ (h₁.trans hi.1) hi.2⟩

end Hilbert16.Insertion

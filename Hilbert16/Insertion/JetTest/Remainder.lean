module

public import Hilbert16.Insertion.JetTest.Taylor

@[expose] public section

/-! At a fixed trial height the normalized Taylor error tends to zero.
Only the original unscaled field and pivot need mixed derivative bounds. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)

theorem remainder (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F)
    (hr : Tendsto (scale R) atTop (𝓝 0)) (v : ℝ) :
    Tendsto (fun i => C.divided (param R i) (scale R i) v -
      table m (fun j => divided R j (D.atHit i)) v) atTop (𝓝 0) := by
  classical
  let g := F ∘ realize C
  let p := param R
  let r := scale R
  let f := fun i t => g (p i,t)
  let y := fun i => r i*v
  have hy : Tendsto y atTop (𝓝 0) := by simpa using hr.mul_const v
  have ht := analytic_segment (Core.realize C hk hf).analytic (large R) tendsto_const_nhds hy
  have he : ∀ i,∃ t,AnalyticOnNhd ℝ (f i) (uIcc 0 (y i)) → t∈uIcc 0 (y i) ∧
      f i (y i) - table m (jet (f i) 0) (y i) = jet (f i) t (m+1) * (y i)^(m+1) / (m+1).factorial := by
    intro i; by_cases hh : AnalyticOnNhd ℝ (f i) (uIcc 0 (y i))
    · obtain ⟨t,hu,hv⟩ := expansion hh m; exact ⟨t,fun _ => ⟨hu,hv⟩⟩
    exact ⟨0,fun h => (hh h).elim⟩
  choose t he using he
  have hv := ht.mono fun i hi => he i hi
  have hu := (large R).prodMk (between_tendsto tendsto_const_nhds hy (hv.mono fun _ h => h.1))
  obtain ⟨M,hM⟩ := (core_iterate C hk hf (m+1)).value
  have hh : ∀ᶠ i in atTop,‖jet (f i) (t i) (m+1)‖ ≤ M := by
    filter_upwards [hu.eventually (change hk hf),((realize_limit C).comp hu).eventually hM] with i hi hM
    change ‖vertical g (m+1) (p i,t i)‖ ≤ M
    rw [hi]; exact hM
  have hd := (hr.zero_mul_isBoundedUnder_le (show IsBoundedUnder (·≤·) atTop
    (fun i => ‖jet (f i) (t i) (m+1)‖) from ⟨M,hh⟩)).mul_const (v^(m+1)/(m+1).factorial)
  rw [zero_mul] at hd
  refine hd.congr' ?_
  filter_upwards [hv,unit R,((large R).prodMk tendsto_const_nhds).eventually (change hk hf)] with i hi hn ha
  have hb : quotients m (jet (f i) 0) (r i) = fun j => divided R j (D.atHit i) := by
    funext j; exact congrArg (· / r i ^ (m-j)) (ha j)
  change r i*jet (f i) (t i) (m+1)*_ = f i (y i)/r i^m - _
  rw [← hb,← scaled m _ v (r i) hn,← sub_div,hi.2]
  dsimp only [y]; rw [mul_pow,pow_succ (r i)]
  change r i ≠ 0 at hn
  field_simp

end Hilbert16.Insertion.JetTest


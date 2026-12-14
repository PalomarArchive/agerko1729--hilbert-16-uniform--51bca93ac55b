module

public import Hilbert16.Elimination.CentreImage

@[expose] public section

/-! Small relative changes at the level of a positive root suffice. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags
variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {k : ℕ}

theorem power_zero (hk : 0 < k) : Tendsto (fun i => u i ^ k) l (𝓝 0) ↔ Tendsto u l (𝓝 0) := by
  constructor
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp h (ε ^ k) (pow_pos hε _)] with i hi
    rw [dist_zero_right,norm_pow] at hi
    rw [dist_zero_right]
    exact lt_of_not_ge fun hn => hi.not_ge (pow_le_pow_left₀ hε.le hn _)
  intro h
  simpa only [zero_pow hk.ne'] using h.pow k

theorem ratio_transfer (h : Tendsto (fun i => (u i - v i) / w i) l (𝓝 0)) {c : ℝ} :
    Tendsto (fun i => u i / w i) l (𝓝 c) ↔ Tendsto (fun i => v i / w i) l (𝓝 c) := by
  constructor
  · intro hu
    simpa only [sub_div,sub_sub_cancel,sub_zero] using hu.sub h
  intro hv
  simpa only [sub_div,sub_add_cancel,zero_add] using h.add hv

theorem ratio_power_change (hk : 0 < k) (h : Tendsto (fun i => (u i - v i)/w i) l (𝓝 0)) :
    Tendsto (fun i => u i ^ k / w i ^ k) l (𝓝 0) ↔ Tendsto (fun i => v i ^ k / w i ^ k) l (𝓝 0) := by
  simp only [← div_pow,power_zero hk]
  exact ratio_transfer h

theorem fraction_power {B : Box} {n : ℕ} (W : Scales B n) (a : Exponent n) (hk : 0 < k) (z) :
    W.monomial (Scales.fraction a k) z ^ k = W.monomial a z := by
  have he := W.monomial_nat (Scales.fraction a k) k
  rw [Scales.nat_fraction _ hk] at he
  exact congrFun he.symm z

end Hilbert16.Insertion

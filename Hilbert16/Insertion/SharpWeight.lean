module

public import Hilbert16.Insertion.GapTransfer

@[expose] public section

/-! Compare any visible weight with a fixed power on a refining ultrafilter.
The cost is bounded before the filter is chosen. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}

def IntervalPower (D : Floor l) (q : ℕ) (v : ι → ℝ) := ∀ᶠ i in l, D.r i^q ≤ v i ∧ v i ≤ 1

structure Sharp (l : Filter ι) (U : ι → ℝ) (a : ℝ) (v : ι → ℝ) : Prop where
  nonzero : ∀ᶠ i in l, v i ≠ 0
  rate : Rate l U a v
  inverse : Rate l U (-a) v⁻¹

variable {D : Floor l} {v : ι → ℝ} {q : ℕ}

theorem interval_power (hv : D.Visible v) (ht : ∀ᶠ i in l, 0 < v i ∧ v i ≤ 1) :
    ∃ q, IntervalPower D q v := by
  obtain ⟨q,b,hb,hh⟩ := hv
  refine ⟨q+1,?_⟩
  filter_upwards [ht,hh,D.pos,D.zero.eventually (eventually_le_nhds hb)] with i hi hh hr he
  rw [Real.norm_eq_abs,abs_of_pos hi.1] at hh
  rw [pow_succ']
  exact ⟨(mul_le_mul_of_nonneg_right he (by positivity)).trans hh,hi.2⟩

theorem sharp_of_log (ht : Tendsto U l atTop) (hv : ∀ᶠ i in l, 0 < v i)
    (h : Tendsto (fun i => -Real.log (v i) / U i) l (𝓝 a)) : Sharp l U a v := by
  refine ⟨hv.mono fun _ hi => hi.ne',?_,?_⟩
  · intro d hd
    filter_upwards [h.eventually (eventually_ge_nhds hd),hv,ht.eventually_gt_atTop 0] with i hi hv hu
    rw [Real.norm_eq_abs,abs_of_pos hv,← Real.exp_log hv,Real.exp_le_exp]
    linarith [(le_div_iff₀ hu).mp hi]
  intro d hd
  filter_upwards [h.eventually (eventually_le_nhds (show a < -d by linarith)),hv,ht.eventually_gt_atTop 0] with i hi hv hu
  change ‖(v i)⁻¹‖ ≤ _
  rw [norm_inv,Real.norm_eq_abs,abs_of_pos hv,← Real.exp_log hv,← Real.exp_neg,Real.exp_le_exp]
  exact (div_le_iff₀ hu).mp hi

theorem IntervalPower.sharp (h : IntervalPower D q v) (u : Ultrafilter ι) (hu : (u : Filter ι) ≤ l) :
    ∃ a ∈ Icc 0 (q:ℝ), Sharp u (clock D) a v := by
  let t := fun i => -Real.log (v i) / clock D i
  have hp : ∀ᶠ i in l, 0 < v i := (D.pos.and h).mono fun _ hi => (pow_pos hi.1 _).trans_le hi.2.1
  have ht : ∀ᶠ i in l, t i ∈ Icc 0 (q:ℝ) := by
    filter_upwards [h,hp,(time D).eventually_gt_atTop 0,weight D q] with i hi hp ht he
    have hh := Real.log_le_log (Real.exp_pos _) (he.le.trans hi.1)
    rw [Real.log_exp] at hh
    exact ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le hi.2)) ht.le,(div_le_iff₀ ht).mpr (by linarith)⟩
  obtain ⟨a,ha,he⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map t) (ht.filter_mono hu)
  exact ⟨a,ha,sharp_of_log ((time D).mono_left hu) (hp.filter_mono hu) he⟩

end Hilbert16.Insertion

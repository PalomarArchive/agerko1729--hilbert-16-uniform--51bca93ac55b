module

public import Hilbert16.Transfer.Sector.Power
public import Hilbert16.Transfer.Sector.Inverse

@[expose] public section

/-! Growth of an envelope along the canonical rays. Only
the unsmoothed positive powers require an angular margin
proportional to their degree. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}

namespace Profile
variable {P : Plane} {D : Profile} {k C r s u : ℝ}


structure Steep (D : Profile) (P : Plane) (k a : ℝ) : Prop where
  margin : 12 ≤ k*|a|
  fast : 12*D.fast ≤ P.size*|a|

lemma Steep.nz (h : D.Steep P k a) : a ≠ 0 := by
  intro he; have ht := h.margin; norm_num [he] at ht

lemma log_change (ha : 0 ≤ a) (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t)
    (hu : 12*a ≤ r*b) (hv : b*(s-r) ≤ 3*t) :
    a*Real.log (4*s) ≤ a*Real.log (4*r) + t/4 := by
  by_cases h : s ≤ r
  · exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) ha).trans
      (le_add_of_nonneg_right (by positivity))
  have h' := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (le_of_not_ge h))
  have hv' := mul_le_mul_of_nonneg_left hv hr.le
  have hh : a*((s-r)/r) ≤ t/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hr]
    linarith only [h',hv']
  have hk := Real.log_le_sub_one_of_pos (div_pos hs hr)
  rw [Real.log_div hs.ne' hr.ne',← div_self hr.ne',← sub_div] at hk
  rw [Real.log_mul (by norm_num) hs.ne',Real.log_mul (by norm_num) hr.ne']
  linarith only [mul_le_mul_of_nonneg_left hk ha,hh]

lemma Steep.growth (h : D.Steep P k a) (hr : P.size ≤ r) (ht : 0 ≤ t) (hs : r ≤ s)
    (hv : |a| *(s-r) ≤ 3*t) : D.weight k s ≤ D.weight k r*Real.exp (t/2) := by
  have hp := (zero_lt_one.trans_le P.large).trans_le hr
  have hq := hp.trans_le hs
  have hd := log_change D.fpos hp hq ht
    (h.fast.trans (mul_le_mul_of_nonneg_right hr (abs_nonneg a))) hv
  have hu : 12*D.high ≤ D.shift k r*|a| := by
    refine (mul_le_mul_of_nonneg_right h.margin D.hpos).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  have hj : D.shift k s - D.shift k r ≤ s-r := by
    unfold shift
    rw [sub_le_iff_le_add,max_le_iff]
    constructor
    · linarith [le_max_left r (k*D.high)]
    linarith [le_max_right r (k*D.high)]
  have hg := log_change D.hpos (D.shift_pos k hp) (D.shift_pos k hq) ht hu
    ((mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans hv)
  have hl : Real.log (2/s) ≤ Real.log (2/r) := Real.log_le_log (by positivity) (by gcongr)
  rw [weight,weight,← Real.exp_add,Real.exp_le_exp]
  unfold heat
  linarith only [hd,hg,mul_le_mul_of_nonneg_left hl D.lpos]

lemma Steep.ray (h : D.Steep P k a) (hz : z ∈ P.region) (ht : 0 ≤ t) :
    P.R z ≤ P.R (path z (P.direction a) t) ∧
    D.weight k (P.R (path z (P.direction a) t)) ≤ D.weight k (P.R z)*Real.exp (t/2) := by
  have hp := abs_pos.mpr h.nz
  have hd := P.dir_R a
  have hm : P.R z ≤ P.R (path z (P.direction a) t) := by
    rw [P.R_path]
    exact le_add_of_nonneg_right (mul_nonneg ((one_div_pos.mpr hp).le.trans hd.1) ht)
  refine ⟨hm,h.growth hz.1.le ht hm ?_⟩
  rw [P.R_path,add_sub_cancel_left,← mul_assoc,mul_comm |a|]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hd.2) ht

lemma Steep.slow (h : D.Steep P k a) (hf : AnalyticOnNhd ℂ f P.region) (hM : 0 ≤ M)
    (hb : ∀ z ∈ P.region, ‖f z‖ ≤ M * D.weight k (P.R z)) :
    P.Slow a f (fun z => M*D.weight k (P.R z)) := by
  refine ⟨h.nz,hf,fun _ hz => (continuousAt_const.mul
    ((D.weight_cont _ (zero_lt_one.trans_le (P.big hz))).comp P.continuousR.continuousAt)).continuousWithinAt,?_⟩
  intro z hz t ht
  rw [mul_assoc]
  exact (hb _ (P.move hz a ht)).trans (mul_le_mul_of_nonneg_left (h.ray hz ht).2 hM)

end Profile
end Hilbert16.Transfer.Sector


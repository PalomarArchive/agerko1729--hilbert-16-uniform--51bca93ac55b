module

public import Hilbert16.Interior.Additive

@[expose] public section

/-! # Monotonicity and endpoint units for rules G and H -/

namespace Hilbert16.Interior.Additive

open Dulac Filter Set Function
open scoped Topology

noncomputable section

variable {v : Params}

theorem clock_lower (h : 0 < lower v) : clock v (lower v) = lower v := by
  simp [clock,h.ne']

theorem clock_deriv (h : 0 < lower v) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (clock v) (1+delta v*lower v/w) w := by
  have hk := hasDerivAt_id' w
  refine (hk.add (((hk.div_const (lower v)).log (div_pos hw h).ne').const_mul
    (delta v*lower v))).congr_deriv ?_
  field_simp

theorem speed_bound {d q w : ℝ} (hq : 0 < q) (hw : q ≤ w) :
    |d*q/w| ≤ |d| := by
  rw [abs_div,abs_mul,abs_of_pos hq,abs_of_pos (hq.trans_le hw),div_le_iff₀ (hq.trans_le hw)]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)

theorem clock_mono (h : 0 < lower v) (hd : |delta v| < 1) :
    StrictMonoOn (clock v) (Ici (lower v)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun _ ht => (clock_deriv h (h.trans_le ht)
    ).continuousAt.continuousWithinAt)
  intro t ht
  have he : lower v ≤ t := interior_subset ht
  rw [(clock_deriv h (h.trans_le he)).deriv]
  linarith [(abs_lt.mp ((speed_bound h he).trans_lt hd)).1]

theorem Corner.mono (h : Corner v) : StrictMonoOn (clock v) (Ici (lower v)) :=
  clock_mono h.pos (h.small.trans (by norm_num))

theorem Corner.strict (h : Corner v) (h' : lower v < corrected v) : lower v < upper v := by
  apply (h.mono.lt_iff_lt (show lower v ∈ Ici (lower v) from mem_Ici.mpr le_rfl) h.correct.1).mp
  rwa [clock_lower h.pos,h.correct.2]

theorem Corner.unique (h : Corner v) {p : ℝ} (hp : lower v ≤ p) (he : clock v p = corrected v) :
    upper v = p := h.mono.injOn h.correct.1 hp (h.correct.2.trans he.symm)

theorem Corner.ratio (h : Corner v) :
    |corrected v/upper v - 1| ≤ |delta v| * Real.exp (-1) := by
  have hs := h.span.1
  have hw := (eq_div_iff h.pos.ne').mp h.span.2
  have hu : corrected v / upper v - 1 = delta v * (Additive.span v / Real.exp (Additive.span v)) := by
    rw [← hw,advance,upper]
    field_simp [h.pos.ne']
    ring
  rw [hu,abs_mul,abs_of_nonneg (div_nonneg hs (Real.exp_pos _).le)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [div_le_iff₀ (Real.exp_pos _),← Real.exp_add]
  linarith [Real.add_one_le_exp (-1 + Additive.span v)]

theorem Corner.log_bound (h : Corner v) : |Real.log (upper v/corrected v)| ≤ 1 := by
  have hp := h.pos.trans_le h.correct.1
  have hQ := h.pos.trans_le h.order
  have hu : |corrected v/upper v - 1| < 1/2 := h.ratio.trans_lt
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by norm_num))).trans_lt h.small)
  have hi := abs_lt.mp hu
  have hr : (1/2:ℝ)*upper v ≤ corrected v := (le_div_iff₀ hp).mp (by linarith [hi.1])
  have hj := Real.log_le_sub_one_of_pos (div_pos hp hQ)
  have hk := Real.log_le_sub_one_of_pos (div_pos hQ hp)
  rw [show corrected v/upper v = (upper v/corrected v)⁻¹ by simp,Real.log_inv] at hk
  rw [inv_div] at hk
  have hb : upper v/corrected v ≤ 2 := (div_le_iff₀ hQ).mpr (by linarith)
  rw [abs_le]
  constructor <;> linarith [hi.2]

def domain (q d : ℝ) : Domain Params :=
  let D := Domain.whole.restrict (fun v : Params => lower v - q)
    (fun _ _ => analyticAt_fst.sub analyticAt_const)
  let D := D.restrict (fun v => corrected v-lower v)
    (fun _ _ => (analyticAt_fst.comp analyticAt_snd).sub analyticAt_fst)
  window D delta (fun _ => analyticAt_snd.comp analyticAt_snd) d

theorem mem_domain (q d : ℝ) (hd : 0 ≤ d) : v ∈ (domain q d).U ↔
    q < lower v ∧ lower v < corrected v ∧ |delta v| < d := by
  change (((v ∈ univ ∧ 0 < lower v-q) ∧ 0 < corrected v-lower v) ∧ 0 < d^2-(delta v)^2) ↔ _
  simp only [mem_univ,true_and,sub_pos,and_assoc]
  rw [← sq_abs (delta v),sq_lt_sq₀ (abs_nonneg _) hd]

theorem corner {q d : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d) (hd' : d ≤ 1/2) (h : v ∈ (domain q d).U) :
    Corner v := by
  obtain ⟨h₁,h₂,h₃⟩ := (mem_domain q d hd).mp h
  exact ⟨hq.trans_lt h₁,h₂.le,h₃.trans_le hd'⟩

end
end Hilbert16.Interior.Additive

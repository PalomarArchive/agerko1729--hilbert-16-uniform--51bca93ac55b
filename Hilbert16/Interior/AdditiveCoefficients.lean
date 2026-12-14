module

public import Hilbert16.Interior.AdditiveGraph

@[expose] public section

/-! # Corrected amplitudes and the physical identity of rule G -/

namespace Hilbert16.Interior.Additive

open Dulac Filter Set Function
open scoped Topology

noncomputable section

variable {Q : Type} {n : ℕ} (E : Profile n) (up : Bool)

def correctAmp (v : Params) (a : Amplitudes n) (i : Fin n) :=
  if E.endAt i = up then a i else a i * endUnit (-E.r i) v

theorem rescale_correct (v : Params) (a : Amplitudes n) : rescale E up v (correctAmp E up v a) = a := by
  funext i
  by_cases h : E.endAt i = up <;> simp [rescale,correctAmp,h,endUnit,Real.exp_neg]

theorem correct_bound {v : Params} (h : Corner v) {a : Amplitudes n} {d : ℝ}
    (ha : ‖a‖ < cap E d) : ‖correctAmp E up v a‖ < d := by
  have hd : ‖a‖*Real.exp ‖E.r‖ < d := (lt_div_iff₀ (Real.exp_pos _)).mp ha
  apply (pi_norm_lt_iff ((mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans_lt hd)).mpr
  intro i
  have hi : |a i| ≤ ‖a‖ := norm_le_pi_norm a i
  rw [Real.norm_eq_abs,correctAmp]
  split
  · exact hi.trans_lt ((le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (norm_nonneg _))).trans_lt hd)
  have hu : 0 < endUnit (-E.r i) v := Real.exp_pos _
  have he := h.endUnit_bound (-E.r i)
  rw [abs_neg] at he
  rw [abs_mul,abs_of_pos hu]
  exact (mul_le_mul hi (he.trans (Real.exp_le_exp.mpr (norm_le_pi_norm E.r i)))
    hu.le (norm_nonneg _)).trans_lt hd

variable (B : Box Q n)

def coeff (w : Box.Params Q n × Plane) : Input Q n :=
  let v := data up (w.1.2.2,w.2)
  (w.1.1,correctAmp B.layers up v (B.amplitudes w.1 w.2),v)

def velocity (w : Box.Params Q n) (t z : ℝ) :=
  slope up 1 * (B.f (w.1,B.X w t,z)-B.f (w.1,0,z)) - (action up t+w.2.2)*z

theorem slope_eq (L : ℝ) : slope up L = L*slope up 1 := by cases up <;> simp [slope]

theorem val_field {w : Box.Params Q n} {a b : ℝ} (h : Valid up (w.2.2,a,b)) (s z : ℝ) :
    (kernel B.layers up).field B.f (coeff up B (w,a,b),s,z) =
      (b-a)*velocity up B w (a+(b-a)*s) z := by
  simp only [kernel,Residual.field,coeff,rescale_correct,h.point_eq,h.span_eq,length,delta_eq,
    B.val_profile,velocity]
  rw [slope_eq up (b-a)]
  ring

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem analytic_coeff {w : Box.Params Q n × Plane} (h : Valid up (w.1.2.2,w.2)) :
    AnalyticAt ℝ (coeff up B) w := by
  have hp : AnalyticAt ℝ (fun z : Box.Params Q n × Plane => (z.1.2.2,z.2)) w :=
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd
  have hv := (analytic_data up _).comp hp
  have ha := B.analytic_coeff false w
  have hA : AnalyticAt ℝ (fun z : Box.Params Q n × Plane => B.amplitudes z.1 z.2) w :=
    analyticAt_fst.comp (analyticAt_snd.comp ha)
  refine (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_pi_iff.mpr ?_).prod hv)
  intro i
  have hi := analyticAt_pi_iff.mp hA i
  unfold correctAmp
  split
  · exact hi
  exact hi.mul ((h.corner.analytic_endUnit _).comp_of_eq hv rfl)

end
end Hilbert16.Interior.Additive

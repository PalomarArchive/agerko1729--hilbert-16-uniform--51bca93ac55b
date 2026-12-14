module

public import Hilbert16.Transfer.ODE.Integral

@[expose] public section

/-! # Derivative majorants for a damped Volterra integral -/

noncomputable section
open Set Function Filter Topology Metric MeasureTheory
namespace Hilbert16.Interior.Contour
open Transfer.ODE

def Cost (m : ℝ → ℝ) (B : ℝ) :=
  ∃ f g : ℝ → ℝ, ContinuousOn g Time ∧
    ∀ t ∈ Time, HasDerivAt f (g t) t ∧ m t ≤ g t ∧ f t ∈ Icc 0 B

namespace Cost
variable {m n : ℝ → ℝ} {B C : ℝ}

theorem pos (h : Cost m B) : 0 ≤ B := by
  obtain ⟨_,_,_,hh⟩ := h
  exact (hh 0 ⟨le_rfl,zero_le_one⟩).2.2.1.trans (hh 0 ⟨le_rfl,zero_le_one⟩).2.2.2

theorem mono (h : Cost m B) (hb : B ≤ C) (hm : ∀ t ∈ Time,n t ≤ m t) : Cost n C := by
  obtain ⟨f,g,hg,hh⟩ := h
  exact ⟨f,g,hg,fun t ht => let h := hh t ht; ⟨h.1,(hm _ ht).trans h.2.1,h.2.2.1,h.2.2.2.trans hb⟩⟩

theorem const (h : 0 ≤ B) : Cost (fun _ => B) B :=
  ⟨fun t => B*t,fun _ => B,continuousOn_const,fun t ht =>
    ⟨((hasDerivAt_id' t).const_mul B).congr_deriv (mul_one B),le_rfl,mul_nonneg h ht.1,mul_le_of_le_one_right h ht.2⟩⟩

theorem add (h : Cost m B) (k : Cost n C) : Cost (m+n) (B+C) := by
  obtain ⟨f,g,hg,h⟩ := h
  obtain ⟨u,v,hv,k⟩ := k
  exact ⟨f+u,g+v,hg.add hv,fun t ht => let h := h _ ht; let k := k _ ht
    ⟨h.1.add k.1,add_le_add h.2.1 k.2.1,add_nonneg h.2.2.1 k.2.2.1,add_le_add h.2.2.2 k.2.2.2⟩⟩

theorem scale (h : Cost m B) (hc : 0 ≤ C) : Cost (fun t => C*m t) (C*B) := by
  obtain ⟨f,g,hg,h⟩ := h
  exact ⟨fun t => C*f t,fun t => C*g t,continuousOn_const.mul hg,fun t ht => let h := h _ ht
    ⟨h.1.const_mul C,mul_le_mul_of_nonneg_left h.2.1 hc,mul_nonneg hc h.2.2.1,mul_le_mul_of_nonneg_left h.2.2.2 hc⟩⟩

theorem sum {I : Type} (s : Finset I) {m : I → ℝ → ℝ} {B : I → ℝ}
    (h : ∀ i ∈ s,Cost (m i) (B i)) : Cost (∑ i ∈ s,m i) (∑ i ∈ s,B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact const le_rfl
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem reflect (h : Cost m B) : Cost (fun t => m (1-t)) B := by
  obtain ⟨f,g,hg,h⟩ := h
  have ht : MapsTo (fun t => 1-t) Time Time := fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  refine ⟨fun t => B-f (1-t),fun t => g (1-t),hg.comp (continuousOn_const.sub continuousOn_id) ht,fun t hs => ?_⟩
  obtain ⟨hd,he,hl,hr⟩ := h _ (ht hs)
  exact ⟨((hd.comp t ((hasDerivAt_id' t).const_sub 1)).const_sub B).congr_deriv (by ring),he,sub_nonneg.mpr hr,sub_le_self _ hl⟩

theorem volterra {q : ℂ} (hq : 0 ≤ q.re) (h : Cost m B) {u : Arc} (hu : ∀ t : Time, ‖u t‖ ≤ m t) :
    ‖Transfer.ODE.volterra q u‖ ≤ B := by
  rw [ContinuousMap.norm_le _ h.pos]
  obtain ⟨f,g,hc,hg⟩ := h
  intro t
  have hsub : uIcc (0:ℝ) t ⊆ Time := by rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2
  have ha := (hc.mono hsub).intervalIntegrable (μ := volume)
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => (hg _ (hsub hs)).1) ha
  change ‖wave (-q) t * ∫ s in 0..(t:ℝ), run (wave q*u) s‖ ≤ B
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1 (.of_forall fun s hs => ?_) ha).trans ?_
  · let w : Time := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
    change ‖wave (-q) t * run (wave q*u) w‖ ≤ _
    rw [run_eq,ContinuousMap.mul_apply,← mul_assoc,norm_mul,norm_mul,norm_wave,norm_wave,← Real.exp_add]
    have hh : (-q).re*(t:ℝ)+q.re*(w:ℝ) ≤ 0 := by
      rw [Complex.neg_re]
      linarith [mul_le_mul_of_nonneg_left (show (w:ℝ) ≤ t from hs.2) hq]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hh)).trans ((hu w).trans (hg _ w.prop).2.1)
  rw [hb]
  exact (sub_le_self _ (hg _ left.prop).2.2.1).trans (hg _ t.prop).2.2.2

end Cost
end Hilbert16.Interior.Contour


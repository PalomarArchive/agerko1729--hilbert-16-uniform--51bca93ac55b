module

public import Hilbert16.Transfer.Freeze.Cutoff

@[expose] public section

/-! Changes of holomorphic slow coordinates under an exponentially
small variation of all active variables. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Transfer
variable {α X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  (l : Filter α) (R : α → ℝ) (f g : α → X)

def Change : Prop := Tendsto (fun x => Real.exp (R x/2) * dist (f x) (g x)) l (𝓝 0)

namespace Change
variable {l R f g} {h k : α → Y} {a : X} {u : Filter α}

lemma mono (H : Change l R f g) (hu : u ≤ l) : Change u R f g := H.mono_left hu

lemma of_dist (hr : Tendsto R l atTop) (he : ∀ᶠ x in l,dist (f x) (g x) ≤ Real.exp (-R x)) :
    Change l R f g := by
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hr.atTop_div_const (by norm_num : (0:ℝ)<2)))
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [he] with x hx
  refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans_eq ?_
  simp only [comp_apply,← Real.exp_add]; congr 1; ring

lemma bound (H : Change l R f g) : ∀ᶠ x in l,dist (f x) (g x) ≤ Real.exp (-(R x/2)) := by
  filter_upwards [H.eventually (eventually_le_nhds one_pos)] with x hx
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hx

lemma gap (H : Change l R f g) (hr : Tendsto R l atTop) :
    Tendsto (fun x => f x - g x) l (𝓝 0) :=
  squeeze_zero_norm' (by simpa only [comp_apply,dist_eq_norm] using H.bound)
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hr.atTop_div_const (by norm_num : (0:ℝ)<2))))

lemma left (H : Change l R f g) (hr : Tendsto R l atTop) (hg : Tendsto g l (𝓝 a)) : Tendsto f l (𝓝 a) := by
  simpa only [zero_add,sub_add_cancel] using (H.gap hr).add hg

lemma dominate (H : Change l R f g) {C : ℝ}
    (he : ∀ᶠ x in l,dist (h x) (k x) ≤ C * dist (f x) (g x)) : Change l R h k := by
  have hh : Tendsto (fun x => C*(Real.exp (R x/2)*dist (f x) (g x))) l (𝓝 0) := by
    simpa only [mul_zero] using H.const_mul C
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ hh
  exact he.mono fun _ hx => (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans_eq (mul_left_comm _ _ _)

lemma analytic [NormedSpace ℂ X] [NormedSpace ℂ Y] [CompleteSpace Y] (H : Change l R f g)
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 a)) {F : X → Y} (hF : AnalyticAt ℂ F a) :
    Change l R (fun x => F (f x)) (fun x => F (g x)) := by
  obtain ⟨K,V,hV,hK⟩ := (hF.contDiffAt (n := 1)).exists_lipschitzOnWith
  exact H.dominate ((hf.eventually hV).and (hg.eventually hV) |>.mono fun _ h => hK.dist_le_mul _ h.1 _ h.2)

lemma prod (H : Change l R f g) (H' : Change l R h k) :
    Change l R (fun x => (f x,h x)) (fun x => (g x,k x)) := by
  have hh := H.max H'
  rw [max_self] at hh
  exact hh.congr' (.of_forall fun _ => (mul_max_of_nonneg _ _ (Real.exp_pos _).le).symm)

lemma add {h k : α → X} (H : Change l R f g) (H' : Change l R h k) :
    Change l R (fun x => f x + h x) (fun x => g x + k x) := by
  have hh := Tendsto.add H H'
  rw [add_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => by positivity) (.of_forall fun _ => ?_) hh
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_add_add_le _ _ _ _) (Real.exp_pos _).le

lemma pi {I : Type*} [Fintype I] {f g : α → I → X}
    (H : ∀ j,Change l R (fun x => f x j) (fun x => g x j)) : Change l R f g := by
  have hh := tendsto_finsetSum Finset.univ (fun j _ => H j)
  rw [Finset.sum_const_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => by positivity) (.of_forall fun x => ?_) hh
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((dist_pi_le_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)).mpr fun j => ?_)
    (Real.exp_pos _).le
  exact Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ j)

lemma exp_ratio {f g : α → ℂ} (H : Change l R f g) (hr : Tendsto R l atTop) :
    Change l R (fun x => Complex.exp (f x)/Complex.exp (g x)) (fun _ => 1) := by
  have hh : Change l R (fun x => f x-g x) (fun _ => 0) := by
    simpa only [Change,dist_zero_right,dist_eq_norm,sub_zero] using H
  simpa only [Complex.exp_sub,Complex.exp_zero] using hh.analytic (H.gap hr) tendsto_const_nhds analyticAt_cexp

lemma exp {f g : α → ℂ} (H : Change l R f g) (hr : Tendsto R l atTop)
    {C : ℝ} (hc : ∀ᶠ x in l,‖Complex.exp (g x)‖ ≤ C) :
    Change l R (fun x => Complex.exp (f x)) (fun x => Complex.exp (g x)) := by
  refine (H.exp_ratio hr).dominate (C := C) (hc.mono fun x hx => ?_)
  simp only [dist_eq_norm]
  calc
    _ = ‖Complex.exp (g x) * (Complex.exp (f x) / Complex.exp (g x) - 1)‖ := by
      rw [mul_sub,mul_div_cancel₀ _ (Complex.exp_ne_zero _),mul_one]
    _ ≤ _ := by rw [norm_mul]; gcongr

end Change
end Hilbert16.Transfer

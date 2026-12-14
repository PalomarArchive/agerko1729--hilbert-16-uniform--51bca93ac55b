module

public import Hilbert16.Interior.ContourArrow

@[expose] public section

/-! Exponential savings with arbitrarily small loss in the exponent. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {α : Type*} {l : Filter α} {Y κ : α → ℝ} {v : α → Site} {s t d γ C : ℝ}

def Saves (l : Filter α) (Y : α → ℝ) (d : ℝ) (f : α → ℝ) :=
  ∀ s < d,Tendsto (fun i => Real.exp (s*Y i)*f i) l (𝓝 0)

namespace Saves
variable {f g : α → ℝ}

lemma lower (h : Saves l Y d f) (hd : s ≤ d) : Saves l Y s f :=
  fun _ ht => h _ (ht.trans_le hd)

lemma zero (h : Saves l Y d f) (hd : 0 < d) : Tendsto f l (𝓝 0) := by
  simpa using h 0 hd

lemma estimate (h : Saves l Y d f) (ht : t < d) :
    ∀ᶠ i in l,f i ≤ Real.exp (-t*Y i) := by
  filter_upwards [(h t ht).eventually_le_const zero_lt_one] with i hi
  rw [neg_mul,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]; exact hi

lemma mono (h : Saves l Y d g) (hh : ∀ᶠ i in l,0 ≤ f i ∧ f i ≤ g i) : Saves l Y d f := by
  intro u hu
  exact squeeze_zero' (hh.mono (fun _ hv => mul_nonneg (Real.exp_pos _).le hv.1))
    (hh.mono (fun _ hv => mul_le_mul_of_nonneg_left hv.2 (Real.exp_pos _).le)) (h u hu)

lemma const (h : Tendsto Y l atTop) (a : ℝ) : Saves l Y 0 (fun _ => a) := by
  intro u hu; simpa only [comp_apply,zero_mul] using (Real.tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg hu)).mul_const a

lemma exp (h : Tendsto Y l atTop) (d : ℝ) : Saves l Y d (fun i => Real.exp (-d*Y i)) := by
  intro u hu
  have hv := Real.tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg (sub_neg.mpr hu))
  simpa only [comp_def,sub_mul,sub_eq_add_neg,neg_mul,add_mul,Real.exp_add] using hv

lemma of_estimate (h : Tendsto Y l atTop) (hf : ∀ i,0 ≤ f i)
    (he : ∀ t < d,∀ᶠ i in l,f i ≤ Real.exp (-t*Y i)) : Saves l Y d f := by
  intro u hu
  obtain ⟨t,h₁,h₂⟩ := exists_between hu
  exact ((exp h t).mono ((he t h₂).mono (fun i hi => ⟨hf i,hi⟩))) u h₁

lemma add (h : Saves l Y d f) (k : Saves l Y d g) : Saves l Y d (fun i => f i+g i) := by
  intro u hu; simpa only [mul_add,zero_add] using (h u hu).add (k u hu)

lemma scale (h : Saves l Y d f) (a : ℝ) : Saves l Y d (fun i => a*f i) := by
  intro u hu; simpa only [mul_left_comm a,mul_zero] using (h u hu).const_mul a

lemma mul (h : Saves l Y s f) (k : Saves l Y t g) : Saves l Y (s+t) (fun i => f i*g i) := by
  intro u hu
  obtain ⟨a,ha,hb⟩ := exists_between (show u-t<s by linarith)
  have hv := (h a hb).mul (k (u-a) (by linarith))
  rw [mul_zero] at hv
  refine hv.congr' (.of_forall (fun i => ?_))
  rw [mul_mul_mul_comm,← Real.exp_add,← add_mul,add_sub_cancel]

lemma prod (h : Saves l Y 0 f) (k : Saves l Y d g) : Saves l Y d (fun i => f i*g i) := by
  simpa using h.mul k

lemma pow (h : Saves l Y d f) (k : ℕ) : Saves l Y ((k+1)*d) (fun i => f i^(k+1)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show (((↑(k+1):ℝ)+1)*d)=((↑k+1)*d)+d by push_cast; ring]
    simpa only [pow_succ] using ih.mul h

lemma sum {ι : Type*} (a : Finset ι) {f : ι → α → ℝ} (h : ∀ j∈a,Saves l Y d (f j)) :
    Saves l Y d (fun i => ∑ j∈a,f j i) := by
  intro u hu
  simpa only [Finset.mul_sum,Finset.sum_const_zero] using tendsto_finsetSum a (fun j hj => h j hj u hu)

end Saves

/-- A sectorial endpoint receding faster than the expansion height,
with logarithmic growth negligible on that height. -/
structure Approach (l : Filter α) (Y κ : α → ℝ) (v : α → Site) (γ : ℝ) : Prop where
  size : Tendsto Y l atTop
  slow : ∀ t>0,∀ᶠ i in l,Real.log ‖Q (v i)‖ ≤ t*Y i
  fast : ∀ t>0,∀ᶠ i in l,t*Y i ≤ κ i
  pos : 0 < γ
  charge : ∀ᶠ i in l,γ*Y i ≤ (L (v i)).re

end Hilbert16.Interior.Contour


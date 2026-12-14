module

public import Hilbert16.Flags.PilotDisc
public import Hilbert16.Flags.SlowLine

@[expose] public section

/-! Two holomorphic probes at a common ordinary center. The
inverse least scale tests lines on both sides. Exponential
decay in time reads a prescribed ordinary point at time zero. -/

noncomputable section
open Function Set Filter Topology Complex Metric
namespace Hilbert16.Flags.RealProfile
open Layout Deck Complexify
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {s : Filter γ}
    {n : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {P : Profile n ι}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {y : ι→ℝ} {φ : β→ℂ→ι→ℂ} {U : β→ℝ→ℝ}
local notation "Y" => (ι→ℂ)

lemma disc_low {u : ℝ} {z : ℂ} (hz : z ∈ closedBall (u:ℂ) 1) :
    u-1 ≤ z.re ∧ |z.im|≤1 := by
  rw [mem_closedBall,dist_eq_norm] at hz
  have hr := (abs_le.mp ((abs_re_le_norm _).trans hz)).1
  rw [sub_re,ofReal_re] at hr
  exact ⟨by linarith,by simpa using (abs_im_le_norm _).trans hz⟩

variable (C : P.Columns E) {b : E} (hy : C.prj (lift y)=incline E b) (L)
include hy

lemma Pilot.radial_line [l.NeBot] (w : E) (B : ℝ) :
    Pilot l B y (fun a z => C.window y (radial b w (L.inverseLeast a z))) := by
  let d a u := L.slow 0 a*(Real.exp (u-1)/2)
  let K := ‖C.inc (incline E w)‖
  have hs := L.slow_grows L.zero_free
  have h' (u : ℝ) : 0 < Real.exp (u-1)/2 := half_pos (Real.exp_pos _)
  have ht : Tendsto (fun x => d x.1 x.2.re) (late l B) atTop := by
    refine tendsto_atTop_mono' _ ?_ ((hs.atTop_mul_const (h' (-B))).comp late.far)
    filter_upwards [late.low,late.far.eventually (hs.eventually_ge_atTop 0)] with x h h₀
    change L.slow 0 x.1*(Real.exp (-B-1)/2) ≤ L.slow 0 x.1*(Real.exp (x.2.re-1)/2)
    gcongr
  refine Pilot.window C hy (fun _ => w) (U:=fun a u => Real.exp (-d a u)*K) ?_ ?_ ?_ ?_ ?_
  · intro a z;unfold inverseLeast;fun_prop
  · intro a u;simp [inverseLeast,← ofReal_exp,← ofReal_mul,← ofReal_neg]
  · filter_upwards [hs.eventually_ge_atTop 0] with a ha u z hz
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [inverseLeast,Complex.norm_exp,Complex.neg_re,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
      Real.exp_le_exp,neg_le_neg_iff,Complex.exp_re]
    apply mul_le_mul_of_nonneg_left _ ha
    obtain ⟨h₁,h₂⟩ := disc_low hz
    have h₃ := abs_le.mp h₂
    have h₄ : 1/2 ≤ Real.cos z.im := by
      nlinarith [Real.one_sub_sq_div_two_le_cos (x:=z.im),h₃.1,h₃.2]
    rw [div_eq_mul_one_div]
    exact mul_le_mul (Real.exp_le_exp.mpr h₁) h₄ (by norm_num) (Real.exp_pos _).le
  · simpa only [zero_mul,comp_apply] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).mul_const K
  filter_upwards [hs.eventually_gt_atTop 0] with a ha
  have he : Tendsto (fun u : ℝ => u-1) atTop atTop := tendsto_id.atTop_add (tendsto_const_nhds (x:=(-1:ℝ)))
  have hv : Tendsto (d a) atTop atTop :=
    ((Real.tendsto_exp_atTop.comp he).atTop_div_const two_pos).const_mul_atTop ha
  simpa only [zero_mul,comp_apply] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hv)).mul_const K

lemma Pilot.ordinary_line {w : β→E} (hw : Tendsto w m (𝓝 b)) (B : ℝ) :
    Pilot m B y (fun x z => C.window y (radial b (w x-b) (Complex.exp (-z)))) := by
  let K x := ‖C.inc (incline E (w x-b))‖
  have ht : Tendsto K m (𝓝 0) := by
    have hv := (C.inc.continuous.tendsto _).comp (((incline E).continuous.tendsto _).comp (hw.sub_const b))
    simpa only [sub_self,map_zero,norm_zero,comp_apply] using hv.norm
  refine Pilot.window C hy (fun x => w x-b) (U:=fun x u => Real.exp (-u+1)*K x)
    (fun x z => analyticAt_id.neg.cexp) (fun x u => by rw [← ofReal_neg,← ofReal_exp,ofReal_im]) ?_ ?_ ?_
  · refine .of_forall fun x u z hz => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_exp,Complex.neg_re,Real.exp_le_exp]
    linarith [(disc_low hz).1]
  · have hv := (ht.comp (late.far (B:=B))).const_mul (Real.exp (B+1))
    rw [mul_zero] at hv
    refine squeeze_zero' (.of_forall fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ?_ hv
    filter_upwards [late.low] with x hx
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
  refine .of_forall fun x => ?_
  have he : Tendsto (fun u : ℝ => -u+1) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x:=(1:ℝ)))
  simpa only [zero_mul,comp_apply] using (Real.tendsto_exp_atBot.comp he).mul_const (K x)

end Hilbert16.Flags.RealProfile



module

public import Hilbert16.Transfer.Layer.Fibres

@[expose] public section

/-! The resonant part vanishes at zero product. Its quotient
by the product is holomorphic and bounded on the same disc. -/

noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
variable {p : P} {M N : ℝ} {f g : Space P → ℂ} {a b : ℂ}
open Metric

def cross (f : Space P → ℂ) (u : P × ℂ) := avg f (u.1,1,u.2)
def divided (f : Space P → ℂ) := ODE.mean clock 1 (ODE.slope (cross f))

lemma shrink {b : ℂ} (hb : ‖b‖ < 2) (t : Time) : ‖b*clock t‖ < 2 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Slow.norm_time _)).trans_lt hb

namespace Fibre
variable (h : Fibre p M f)
include h

lemma center : avg f (p,0,0) = f (p,0,0) := by
  have hz := Good.unit (a := 0) (b := 0) (by norm_num) (by norm_num)
  have he : read f (p,0,0) = ContinuousMap.const Time (f (p,0,0)) :=
    read_congr (h.spin hz) _ (fun _ => by simp [rotate_apply])
  simp [avg,mean,he,integral_const]

lemma cross_zero : cross f (p,0) = f (p,0,0) := by
  have hi : ∀ᶠ t : ℝ in atTop, avg f (p,↑(Real.exp (-t)),0) = avg f (p,1,0) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hu (u : Time) : Good (1*Complex.exp (-(t:ℂ)*u)) (0*Complex.exp ((t:ℂ)*u)) := by
      rw [one_mul,zero_mul]
      exact .unit (Slow.phase_le (q := (t:ℂ)) ht u) (by norm_num)
    simpa [flow,right,Complex.ofReal_exp] using h.invariant hu right
  have ht : Tendsto (fun t : ℝ => (↑(Real.exp (-t)):ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hc := (h.average.hol (Good.unit (a := 0) (b := 0) (by norm_num) (by norm_num))).continuousAt
  have hv := hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds (ht.prodMk_nhds tendsto_const_nhds))
  rw [← h.center]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hi.mono fun _ h => h.symm)) hv

lemma section_hol (hb : ‖b‖ < 2) : AnalyticAt ℂ (cross f) (p,b) :=
  (h.average.hol (.one hb)).comp_of_eq (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl

lemma divided_hol (hb : ‖b‖ < 2) : AnalyticAt ℂ (divided f) (p,b) :=
  ODE.mean_hol fun t => slope_hol (h.section_hol (shrink hb t))

lemma divided_eq (hb : ‖b‖ < 2) : b*divided f (p,b) = cross f (p,b)-f (p,0,0) := by
  let F := cross f
  let u := ODE.pull clock (ODE.slope F) (p,b)
  have hd (t : Time) : HasDerivAt (fun s : ℝ => F (p,b*s)) ((b • u) t) (t:ℝ) := by
    have hu := (slope_deriv (h.section_hol (shrink hb t))).comp_of_eq (t:ℝ) ((ofReal_deriv t).const_mul b) rfl
    refine hu.congr_deriv ?_
    simp only [ContinuousMap.smul_apply,u,F,pull_eq (fun t => slope_hol (h.section_hol (shrink hb t))),
      smul_eq_mul,mul_one,mul_comm]
  have ht := integral_FTC hd
  simpa [u,F,divided,ODE.mean,h.cross_zero,smul_eq_mul] using ht

lemma slope_cross (hb : ‖b‖ ≤ 1) : ‖ODE.slope (cross f) (p,b)‖ ≤ 2*M := by
  have he : ‖b‖ < 2 := by linarith
  rw [← (slope_deriv (h.section_hol he)).deriv,show 2*M=M/(1/2) by ring]
  refine Slow.cauchy (by norm_num) fun t ht => ?_
  change dist t b ≤ 1/2 at ht
  rw [dist_eq_norm] at ht
  have ht' : ‖t‖ < 2 := by linarith [norm_sub_norm_le t b]
  exact ⟨(slope_deriv (h.section_hol ht')).differentiableAt,h.average.bound (.one ht')⟩

lemma divided_bound (hb : ‖b‖ < 2) : ‖divided f (p,b)‖ ≤ 2*M := by
  by_cases hs : ‖b‖ ≤ 1
  · refine ODE.mean_bound (fun t => slope_hol (h.section_hol (shrink hb t))) fun t => ?_
    rw [ContinuousMap.one_apply,one_mul]
    apply h.slope_cross
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Slow.norm_time _)).trans hs
  refine (le_mul_of_one_le_left (norm_nonneg _) (le_of_not_ge hs)).trans ?_
  rw [← norm_mul,h.divided_eq hb]
  have he := h.bound (Good.unit (a := 0) (b := 0) (by norm_num) (by norm_num))
  exact (norm_sub_le _ _).trans ((add_le_add (h.average.bound (.one hb)) he).trans_eq (by ring))

lemma divided_sub (k : Fibre p N g) (hb : ‖b‖ < 2) :
    divided (f-g) (p,b) = divided f (p,b)-divided g (p,b) := by
  have he (z : ℂ) (hz : ‖z‖ < 2) (hne : z ≠ 0) :
      divided (f-g) (p,z) = divided f (p,z)-divided g (p,z) := by
    apply mul_left_cancel₀ hne
    rw [mul_sub,(h.sub k).divided_eq hz,h.divided_eq hz,k.divided_eq hz,Pi.sub_apply,
      show cross (f-g) (p,z)=cross f (p,z)-cross g (p,z) from mean_sub (h.spin (.one hz)) (k.spin (.one hz))]
    ring
  rcases ne_or_eq b 0 with hv|rfl
  · exact he b hb hv
  have hf := (slope_deriv ((h.sub k).divided_hol hb)).continuousAt
  have hg := (slope_deriv (h.divided_hol hb)).continuousAt.sub (slope_deriv (k.divided_hol hb)).continuousAt
  apply tendsto_nhds_unique (l := 𝓝[≠] (0:ℂ)) (hf.tendsto.mono_left nhdsWithin_le_nhds)
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [(continuous_norm.continuousAt.eventually_lt continuousAt_const hb).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hn using (he z hz hn).symm

end Fibre
end Hilbert16.Transfer.Layer


module

public import Hilbert16.Flags.ForwardArc

@[expose] public section

/-! The least scale does not depend on the background. Its
inverse gives analytic radial probes on the entire forward strip. -/

noncomputable section
open Function Filter Set Topology Complex Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (y w : ι → ℝ) (a : α)

def inverseLeast (t : ℂ) := Complex.exp (-((L.slow 0 a:ℂ)*Complex.exp t))
def probeLine (t : ℂ) := lift y+(L.inverseLeast a t) • lift w

lemma inverseLeast_eq (b : Fin (n+1) → ℂ → ℂ) (t : ℂ) :
    L.inverseLeast a t = (Complex.exp (L.path a b 0 t))⁻¹ := by
  rw [path_rule,rule,ite_eq_right L.zero_free,ite_eq_left rfl,inverseLeast,Complex.exp_neg]

lemma inverseLeast_bound {B : ℝ} {z : ℂ} (hz : z ∈ window B) (ha : 0 ≤ L.slow 0 a) :
    ‖L.inverseLeast a z‖ ≤ Real.exp (-(L.slow 0 a*(Real.exp (-B-1)/2))) := by
  rw [inverseLeast,Complex.norm_exp,Complex.neg_re,Complex.mul_re,ofReal_im,ofReal_re,zero_mul,sub_zero,
    Real.exp_le_exp,neg_le_neg_iff,Complex.exp_re]
  apply mul_le_mul_of_nonneg_left _ ha
  have hc := Real.one_sub_sq_div_two_le_cos (x:=z.im)
  have hx := abs_lt.mp hz.2
  have hu : 1/2 ≤ Real.cos z.im := by nlinarith [hx.1,hx.2]
  rw [div_eq_mul_one_div]
  exact mul_le_mul (Real.exp_le_exp.mpr hz.1.le) hu (by norm_num) (Real.exp_pos _).le

theorem probeLine_forward [l.NeBot] (B : ℝ) : ForwardArc l B y (L.probeLine y w) := by
  have h := (L.slow_grows L.zero_free)
  have ht := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (h.atTop_mul_const (half_pos (Real.exp_pos (-B-1)))))).mul_const ‖lift w‖
  rw [zero_mul] at ht
  refine ⟨.of_forall fun a z _ => ?_,.of_forall fun a z _ => ?_,_,ht,?_⟩
  · unfold probeLine inverseLeast;fun_prop
  · ext i;simp only [probeLine,inverseLeast,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complexify.lift,comp_apply,map_add,map_mul,
        map_neg,← Complex.exp_conj,conj_ofReal]
  filter_upwards [h.eventually_ge_atTop 0] with a ha z hz
  rw [probeLine,add_sub_cancel_left,norm_smul]
  exact mul_le_mul_of_nonneg_right (L.inverseLeast_bound a hz ha) (norm_nonneg _)

lemma ForwardArc.stationary {a : β → ι → ℝ} (h : Tendsto a m (𝓝 y)) (B : ℝ) :
    ForwardArc m B y (fun x _ => lift (a x)) := by
  have ht := (((analytic_lift y).continuousAt.tendsto.comp h).sub_const (lift y)).norm
  rw [sub_self,norm_zero] at ht
  exact ⟨.of_forall fun _ _ _ => analyticAt_const,.of_forall fun x _ _ => funext fun j => (conj_ofReal _).symm,
    _,ht,.of_forall fun _ _ _ => le_rfl⟩

end Hilbert16.Flags.Layout



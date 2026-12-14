module

public import Hilbert16.Transfer.Layer.Residual
public import Hilbert16.Transfer.ODE.Near

@[expose] public section

/-! The growth cost is proportional to the integral of the layers.
In particular it is subexponential in the rate modulus. -/

noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}

lemma small_layers {F : ℂ × ℂ → ℂ} (h : ∀ {a b}, Good a b → AnalyticAt ℂ F (a,b) ∧ ‖F (a,b)‖ ≤ M)
    (h₀ : F (0,0) = 0) (ht : Good a b) : ‖F (a,b)‖ ≤ 2*M*(‖a‖+‖b‖) := by
  let c := ‖a‖+‖b‖
  have hM := (norm_nonneg _).trans (h ht).2
  by_cases hc : c ≤ 1/2
  swap
  · exact (h ht).2.trans (by change M ≤ 2*M*c; nlinarith)
  rcases eq_or_lt_of_le (show 0 ≤ c by unfold c; positivity) with hz|hp
  · have ha : a = 0 := norm_eq_zero.mp (by unfold c at hz; linarith [norm_nonneg a,norm_nonneg b])
    have hb : b = 0 := norm_eq_zero.mp (by unfold c at hz; linarith [norm_nonneg a,norm_nonneg b])
    simp [ha,hb,h₀]
  let y := fun z : ℂ => (z*(a/c),z*(b/c))
  have hi (v z : ℂ) (hv : ‖v‖ ≤ c) (hz : ‖z‖ ≤ 1) : ‖z*(v/c)‖ ≤ 1 := by
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact (mul_le_of_le_one_left (by positivity) hz).trans ((div_le_one hp).mpr hv)
  have hj (z : ℂ) (hz : ‖z‖ ≤ 1) : Good (y z).1 (y z).2 :=
    .unit (hi a z (le_add_of_nonneg_right (norm_nonneg _)) hz) (hi b z (le_add_of_nonneg_left (norm_nonneg _)) hz)
  have hd : Slow.Taylor.Disc (F ∘ y) 1 M := by
    refine ⟨by norm_num,fun z hz => (h (hj z hz)).1.comp_of_eq ?_ rfl,fun z hz => (h (hj z hz)).2⟩
    exact (analyticAt_id.mul analyticAt_const).prod (analyticAt_id.mul analyticAt_const)
  have he : ‖(c:ℂ)‖ = c := by simp [abs_of_pos hp]
  have hu := hd.truncate (z := (c:ℂ)) (by rwa [div_one,he]) 1
  have h' : y c = (a,b) := by
    unfold y
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  have h'' : y 0 = (0,0) := by simp [y]
  simpa [Slow.Taylor.expand,Slow.Taylor.term,h',h'',h₀,abs_of_pos hp] using hu

lemma Law.Valid.lip_layers {L : Law P} (h : L.Valid p) (hs : s ∈ tube L.width) (ht : Good a b)
    {z w : ℂ} (hz : ‖z‖ ≤ L.radius) (hw : ‖w‖ ≤ L.radius) :
    ‖L.field (((p,s),a,b),z)-L.field (((p,s),a,b),w)‖ ≤ (‖a‖+‖b‖)*‖z-w‖ := by
  let F := fun x : ℂ × ℂ => L.field (((p,s),x),z)-L.field (((p,s),x),w)
  have hi {a b} (ht : Good a b) : AnalyticAt ℂ F (a,b) ∧ ‖F (a,b)‖ ≤ ‖z-w‖/200 := by
    have hv {z} (hz : ‖z‖ ≤ L.radius) : AnalyticAt ℂ (fun x => L.field (((p,s),x),z)) (a,b) :=
      (h.hol hs ht hz).comp_of_eq ((analyticAt_const.prod analyticAt_id).prod analyticAt_const) rfl
    exact ⟨(hv hz).sub (hv hw),h.lip hs ht hz hw⟩
  have he := small_layers hi (by simp only [F,h.origin hs hz,h.origin hs hw,sub_self]) ht
  exact he.trans (by nlinarith [mul_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg (z-w))])

def cost (n r t : ℝ) := n*(Real.exp (-r*t)+Real.exp (-r*(1-t)))
def multiplier (n r t : ℝ) := Real.exp ((2*n/r)*(1-Real.exp (-r*t)+Real.exp (-r*(1-t))))

def weight (n r : ℝ) (hn : 0 ≤ n) (hr : 0 < r) : Weight where
  w := multiplier n r
  cost := cost n r
  max := Real.exp (4*n/r)
  cts := by unfold multiplier; fun_prop
  cont := by unfold cost; fun_prop
  deriv t := by
    have h₁ := ((hasDerivAt_id' t).const_mul (-r)).exp
    have h₂ := (((hasDerivAt_id' t).const_sub 1).const_mul (-r)).exp
    refine (((h₁.const_sub 1).add h₂).const_mul (2*n/r)).exp.congr_deriv ?_
    simp only [cost,multiplier,Pi.add_apply]
    field_simp

  nonneg _ := by unfold cost; positivity
  lower t := by
    have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) t.2.1)
    rw [multiplier,Real.one_le_exp_iff]
    exact mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr h) (Real.exp_pos _).le)
  upper t := by
    have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (sub_nonneg.mpr t.2.2))
    rw [multiplier,Real.exp_le_exp,show 4*n/r = (2*n/r)*2 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-r*(t:ℝ))]) (by positivity)

end Hilbert16.Transfer.Layer


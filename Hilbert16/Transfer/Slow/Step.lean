module

public import Hilbert16.Transfer.Slow.Law

@[expose] public section

/-! The homological equation holds exactly across consecutive iterates. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def euler (F : Phase P → ℂ) (w : Phase P) := w.2*slope F w-F w

namespace Law

variable {L : Law P} {p : P} {b : ℝ} {s z : ℂ} {U V : Phase P → ℂ}

variable (h : L.Valid p) (hb : b ≤ L.width) (hu : Normal p b L.small U) (hp : 0 < b)
include h hb hu hp

lemma lift_slope (hs : s ∈ tube b) (hz : ‖z‖ < 2) :
    slope (L.lift U) ((p,s),z) = slope U ((p,s),z) + L.amplitude U (p,s) := by
  have hd := slope_deriv ((lift_uniform h hb hu.toUniform hp).hol hs hz)
  have he := (slope_deriv (hu.hol hs hz)).add ((hasDerivAt_id' z).mul_const (L.amplitude U (p,s)))
  simpa only [one_mul] using hd.unique he

lemma lift_euler (hs : s ∈ tube b) (hz : ‖z‖ < 2) :
    euler (L.lift U) ((p,s),z) = euler U ((p,s),z) := by
  rw [euler,lift_slope h hb hu hp hs hz,lift,euler]
  ring

lemma lift_slope_zero (hs : s ∈ tube b) : slope (L.lift U) ((p,s),0) = L.amplitude U (p,s) := by
  rw [lift_slope h hb hu hp hs (by norm_num),hu.slope0 hs,zero_add]

theorem error_slope_zero (hs : s ∈ tube b) : slope (L.error U) ((p,s),0) = 0 := by
  have hz : ‖(0:ℂ)‖ < 2 := by norm_num
  have hl := lift_uniform h hb hu.toUniform hp
  have hv := hl.hol hs hz
  have ha : (fun t => slope (L.lift U) ((p,t),0)) =ᶠ[𝓝 s] fun t => L.amplitude U (p,t) :=
    ((tube_open b).eventually_mem hs).mono fun _ ht => lift_slope_zero h hb hu hp ht
  have hv' := (speed_deriv (slope_hol hv)).unique
    ((amplitude_deriv h hb hu.toUniform hs).congr_of_eventuallyEq ha)
  have hd := slope_deriv (error_hol h hb hu.toUniform hp hs hz)
  have hg := (slope_deriv (h.hol (tube_mono hb hs) (hl.bound hs hz))).comp_of_eq 0 (slope_deriv hv) rfl
  rw [hd.unique ((slope_deriv (speed_hol hv)).sub hg), mixed hv,hv',lift_slope_zero h hb hu hp hs,
    show L.lift U ((p,s),0) = U ((p,s),0) by simp [lift],coeff]
  ring

lemma update_hol (hs : s ∈ tube b) (hz : ‖z‖ < 2) : AnalyticAt ℂ (L.update U) ((p,s),z) := by
  have hi : AnalyticAt ℂ (invert (L.error U)) ((p,s),z) :=
    invert_hol fun _ => error_hol h hb hu.toUniform hp hs (by simpa)
  exact (h.hstep.comp_of_eq (analyticAt_fst.comp analyticAt_fst) rfl).mul hi

lemma update_slope (hs : s ∈ tube b) (hz : ‖z‖ < 2) :
    slope (L.update U) ((p,s),z) = L.step p*slope (invert (L.error U)) ((p,s),z) := by
  have hi : AnalyticAt ℂ (invert (L.error U)) ((p,s),z) :=
    invert_hol fun _ => error_hol h hb hu.toUniform hp hs (by simpa)
  exact (slope_deriv (update_hol h hb hu hp hs hz)).unique ((slope_deriv hi).const_mul (L.step p))

lemma update_slope_zero (hs : s ∈ tube b) : slope (L.update U) ((p,s),0) = 0 := by
  rw [update_slope h hb hu hp hs (by norm_num),
    (slopes_zero (error_hol h hb hu.toUniform hp hs (by norm_num))).2,mul_zero]

theorem update_equation (hs : s ∈ tube b) (hz : ‖z‖ < 2) :
    euler (L.update U) ((p,s),z) = L.step p*L.error U ((p,s),z) := by
  have he := invert_equation hz (fun _ ht => error_hol h hb hu.toUniform hp hs ht)
  rw [error_slope_zero h hb hu hp hs,mul_zero,sub_zero] at he
  rw [euler,update_slope h hb hu hp hs hz,update,← he]
  ring

end Law
end Hilbert16.Transfer.Slow


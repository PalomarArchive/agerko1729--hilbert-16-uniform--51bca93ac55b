module

public import Hilbert16.Transfer.Slow.Iteration

@[expose] public section

/-! Along the fast exponential, the residual is bounded by the last
difference of the iterates. This estimate holds for all complex rates
in the right half-plane. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def path (p : P) (q : ℂ) (t : ℝ) : Phase P := ((p,t),signal (-q) t)

lemma phase_le {q : ℂ} (hq : 0 ≤ q.re) (t : Time) : ‖signal (-q) t‖ ≤ 1 := by
  rw [signal,← wave_apply]
  rw [norm_wave,Real.exp_le_one_iff,Complex.neg_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.2.1

lemma path_deriv {p : P} {q : ℂ} {t : ℝ} {U : Phase P → ℂ} (h : AnalyticAt ℂ U (path p q t)) :
    HasDerivAt (fun t => U (path p q t)) (speed U (path p q t) - q*signal (-q) t*slope U (path p q t)) t := by
  have hv := (((hasDerivAt_const (t:ℂ) p).prodMk (hasDerivAt_id' (t:ℂ))).prodMk
    (((hasDerivAt_id' (t:ℂ)).const_mul (-q)).cexp))
  have hd := (h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (t:ℂ) hv rfl).comp_of_eq t (ofReal_deriv t) rfl
  refine hd.congr_deriv ?_
  rw [mul_one,mul_one,show (((0:P),1),Complex.exp (-q*(t:ℂ)) * -q) =
    (((0,1),0):Phase P) - (q*signal (-q) t) • (0,1) by simp [signal,mul_comm],map_sub,map_smul]
  rfl

lemma euler_hol {U : Phase P → ℂ} {w} (h : AnalyticAt ℂ U w) : AnalyticAt ℂ (euler U) w :=
  (analyticAt_snd.mul (slope_hol h)).sub h

namespace Law

variable {L : Law P} {p : P} {b : ℝ} {s z : ℂ} {U V : Phase P → ℂ}

variable (h : L.Valid p) {q : ℂ} (hq : 0 < q.re) (hi : q * L.step p = 1) {j : ℕ}
  (he : L.scale j p ≤ 1)
include h hq hi he

theorem approximation :
    ∃ r : Arc, ‖r‖ ≤ ‖q‖*(3*(L.scale j p^(j+1)*L.small)) ∧
      let f := fun t => L.profile j (path p q t)
      f 0 = L.initial p ∧ ∀ t : Time, ‖f t‖ ≤ L.radius ∧
        HasDerivAt f (-q*f t+L.field ((p,clock t),f t)+r t) (t:ℝ) := by
  let U := L.series (j+1)-L.series j
  have hp := half_pos L.wpos
  have hb := half_le_self L.wpos.le
  have ho := order h j he
  have hs (t : Time) := tube_time hp t
  have hz (t : Time) : ‖signal (-q) t‖ < 2 := (phase_le hq.le t).trans_lt (by norm_num)
  have hu (t : Time) : AnalyticAt ℂ U (path p q t) := ho.decay.hol (hs t) (hz t)
  let r : Arc := ⟨fun t => q*euler U (path p q t),continuous_iff_continuousAt.mpr fun t =>
    continuousAt_const.mul ((path_deriv (euler_hol (hu t))).continuousAt.comp continuous_subtype_val.continuousAt)⟩
  have hw := ho.decay.positive hp
  refine ⟨r,(ContinuousMap.norm_le _ (by positivity)).mpr ?_,?_,?_⟩
  · intro t
    change ‖q * euler U (path p q t)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ho.decay.eulers (hs t) (phase_le hq.le t)) (norm_nonneg _)
  · simp [profile,path,lift_initial]
  intro t
  have hv := profile_bound h j he
  refine ⟨hv.bound (hs t) (hz t), (path_deriv (hv.hol (hs t) (hz t))).congr_deriv ?_⟩
  have he' := update_equation h hb ho.first hp (hs t) (hz t)
  change euler (L.series (j+1)) (path p q t) = L.step p*L.error (L.series j) (path p q t) at he'
  have he'' := lift_euler h hb ho.first hp (hs t) (hz t)
  change euler (L.profile j) (path p q t) = euler (L.series j) (path p q t) at he''
  have ht : r t = L.error (L.series j) (path p q t)-q * euler (L.profile j) (path p q t) := by
    change q * euler (L.series (j+1)-L.series j) (path p q t) = _
    rw [euler_sub (w := path p q t) (ho.next.hol (hs t) (hz t)) (ho.first.hol (hs t) (hz t)),
      he',← he'',mul_sub,← mul_assoc,hi,one_mul]
  rw [ht]
  change _ = -q*L.profile j (path p q t) + _ + (speed (L.profile j) (path p q t) -
    L.field ((p,clock t),L.profile j (path p q t)) - q*(signal (-q) t*slope (L.profile j) (path p q t)-_))
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : State E → ℂ} {Q A : E → ℂ}
  {B : Set E} {x : E} {u : Arc}

theorem endpoint (H : Stable g Q A B L.radius L.size) (hx : x ∈ B) (hu : ‖u‖ ≤ L.radius)
    (hu' : ODE.step g Q A (x,u) = u) (hed : ∀ s z, L.field ((p,s),z) = g (x,s,z))
    (heq : Q x = q) (ha : L.initial p = A x) :
    ‖u right - L.profile j ((p,1),Complex.exp (-q))‖ ≤
      6*L.small*‖q‖/q.re*L.scale j p^(j+1) := by
  obtain ⟨r,hr,h₀,hd⟩ := approximation h hq hi he
  have ht := H.compare hx hu hu' (h₀.trans ha) (fun t => (hd t).1)
    (r := r) (fun t => by rw [heq,← hed]; exact (hd t).2) right
  rw [heq] at ht
  have ha' : path p q (right:ℝ) = ((p,1),Complex.exp (-q)) := by simp [path,right,signal]
  rw [ha'] at ht
  refine ht.trans ?_
  calc
    _ ≤ 2 * (‖q‖*(3*(L.scale j p^(j+1)*L.small))/q.re) := by gcongr
    _ = _ := by ring

end Law
end Hilbert16.Transfer.Slow


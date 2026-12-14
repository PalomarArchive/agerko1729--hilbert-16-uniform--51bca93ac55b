module

public import Hilbert16.Transfer.Slow.Region

@[expose] public section

/-! Integrating the resonant coefficient along the slow variable
enforces both the resonance equation and the exact initial condition. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

structure Uniform (p : P) (b R : ℝ) (U : Phase P → ℂ) : Prop where
  hol : ∀ {s z}, s ∈ tube b → ‖z‖ < 2 → AnalyticAt ℂ U ((p,s),z)
  bound : ∀ {s z}, s ∈ tube b → ‖z‖ < 2 → ‖U ((p,s),z)‖ ≤ R

structure Normal (p : P) (b r : ℝ) (U : Phase P → ℂ) : Prop extends Uniform p b r U where
  slope0 : ∀ {s}, s ∈ tube b → slope U ((p,s),0) = 0

structure Law (P : Type*) where
  initial : P → ℂ
  step : P → ℂ
  field : Phase P → ℂ
  radius : ℝ
  size : ℝ
  width : ℝ
  small : ℝ
  wpos : 0 < width
  wle : width ≤ 1
  spos : 0 < small
  radius_le : small + 4*small*Real.exp (2*size) ≤ radius
  mpos : 0 ≤ size

namespace Law

variable {L : Law P} {p : P} {b : ℝ} {s z : ℂ} {U V : Phase P → ℂ}

structure Valid (L : Law P) (p : P) : Prop where
  hol : ∀ {s z}, s ∈ tube L.width → ‖z‖ ≤ L.radius → AnalyticAt ℂ L.field ((p,s),z)
  hstep : AnalyticAt ℂ L.step p
  hinitial : AnalyticAt ℂ L.initial p
  initial_le : ‖L.initial p‖ ≤ L.small
  bound : ∀ {s z}, s ∈ tube L.width → ‖z‖ ≤ L.radius → ‖L.field ((p,s),z)‖ ≤ L.size
  deriv_bound : ∀ {s z}, s ∈ tube L.width → ‖z‖ ≤ L.radius → ‖slope L.field ((p,s),z)‖ ≤ L.size
  lip : ∀ {s v w}, s ∈ tube L.width → ‖v‖ ≤ L.radius → ‖w‖ ≤ L.radius →
    ‖L.field ((p,s),v)-L.field ((p,s),w)‖ ≤ L.size*‖v-w‖
  deriv_lip : ∀ {s v w}, s ∈ tube L.width → ‖v‖ ≤ L.radius → ‖w‖ ≤ L.radius →
    ‖slope L.field ((p,s),v)-slope L.field ((p,s),w)‖ ≤ L.size*‖v-w‖

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma small_le (L : Law P) : L.small ≤ L.radius :=
  (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) L.spos.le) (Real.exp_pos _).le)).trans L.radius_le

def coeff (L : Law P) (U : Phase P → ℂ) (w : P × ℂ) := slope L.field (w,U (w,0))
def amplitude (L : Law P) (U : Phase P → ℂ) (w : P × ℂ) :=
  (L.initial w.1-U ((w.1,0),1)) * Complex.exp (line (L.coeff U) w)
def lift (L : Law P) (U : Phase P → ℂ) (w : Phase P) := U w + w.2*L.amplitude U w.1
def error (L : Law P) (U : Phase P → ℂ) (w : Phase P) :=
  speed (L.lift U) w - L.field (w.1,L.lift U w)
def update (L : Law P) (U : Phase P → ℂ) (w : Phase P) := L.step w.1.1*invert (L.error U) w

lemma lift_initial (L : Law P) (U : Phase P → ℂ) (p : P) : L.lift U ((p,0),1) = L.initial p := by
  simp [lift,amplitude,line]

variable (h : L.Valid p) (hb : b ≤ L.width) (hu : Uniform p b L.small U)
include h hb hu

lemma coeff_good (hs : s ∈ tube b) :
    AnalyticAt ℂ (L.coeff U) (p,s) ∧ ‖L.coeff U (p,s)‖ ≤ L.size := by
  have ht := tube_mono hb hs
  have hv := (hu.bound hs (z := 0) (by norm_num)).trans L.small_le
  have ha := (hu.hol hs (z := 0) (by norm_num)).comp_of_eq (x := (p,s))
    (analyticAt_id.prod (analyticAt_const (v := (0:ℂ)))) rfl
  exact ⟨(slope_hol (h.hol ht hv)).comp_of_eq (analyticAt_id.prod ha) rfl,h.deriv_bound ht hv⟩

lemma coeff_line (hs : s ∈ tube b) :
    AnalyticAt ℂ (line (L.coeff U)) (p,s) ∧ ‖line (L.coeff U) (p,s)‖ ≤ 2*L.size := by
  have h' t := coeff_good h hb hu (tube_mul_time hs t)
  exact ⟨line_hol (fun t => (h' t).1),
    (line_bound (fun t => (h' t).1) (fun t => (h' t).2)).trans
    (mul_le_mul_of_nonneg_right (tube_bound (hb.trans L.wle) hs) L.mpos)⟩

lemma amplitude_deriv (hs : s ∈ tube b) :
    HasDerivAt (fun x => L.amplitude U (p,x)) (L.amplitude U (p,s)*L.coeff U (p,s)) s := by
  have hd := line_deriv (fun t => (coeff_good h hb hu (tube_mul_time hs t)).1)
  exact (hd.cexp.const_mul (L.initial p-U ((p,0),1))).congr_deriv (mul_assoc _ _ _).symm

variable (hp : 0 < b)
include hp

lemma amplitude_hol (hs : s ∈ tube b) : AnalyticAt ℂ (L.amplitude U) (p,s) := by
  have ht : AnalyticAt ℂ (fun w : P × ℂ => ((w.1,(0:ℂ)),(1:ℂ))) (p,s) :=
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_const
  have ha := (hu.hol (tube_zero hp) (z := 1) (by norm_num)).comp_of_eq ht rfl
  exact ((h.hinitial.comp_of_eq analyticAt_fst rfl).sub ha).mul (coeff_line h hb hu hs).1.cexp

lemma amplitude_bound (hs : s ∈ tube b) : ‖L.amplitude U (p,s)‖ ≤ 2*L.small*Real.exp (2*L.size) := by
  have hi := hu.bound (tube_zero hp) (z := 1) (by norm_num)
  have hc := (coeff_line h hb hu hs).2
  rw [amplitude,norm_mul]
  apply mul_le_mul _ ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hc))
    (norm_nonneg _) (mul_nonneg (by norm_num) L.spos.le)
  exact (norm_sub_le _ _).trans (by linarith [h.initial_le])

theorem lift_uniform : Uniform p b L.radius (L.lift U) := by
  constructor
  · intro s z hs hz
    exact (hu.hol hs hz).add (analyticAt_snd.mul ((amplitude_hol h hb hu hp hs).comp_of_eq analyticAt_fst rfl))
  intro s z hs hz
  apply le_trans _ L.radius_le
  calc
    _ ≤ ‖U ((p,s),z)‖ + ‖z‖*‖L.amplitude U (p,s)‖ := by rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ L.small + 2*(2*L.small*Real.exp (2*L.size)) :=
      add_le_add (hu.bound hs hz) (mul_le_mul hz.le (amplitude_bound h hb hu hp hs) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

lemma error_hol (hs : s ∈ tube b) (hz : ‖z‖ < 2) : AnalyticAt ℂ (L.error U) ((p,s),z) := by
  have hl := lift_uniform h hb hu hp
  have hv := hl.hol hs hz
  exact (speed_hol hv).sub ((h.hol (tube_mono hb hs) (hl.bound hs hz)).comp_of_eq (analyticAt_fst.prod hv) rfl)

end Law
end Hilbert16.Transfer.Slow


module

public import Hilbert16.Transfer.Slow.Step

@[expose] public section

/-! The lift is Lipschitz for the uniform norm on the full phase disc.
Only the derivative in slow time requires a loss of domain. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

namespace Uniform
variable {p : P} {U V : Phase P → ℂ} {b c R S : ℝ}

lemma restrict (h : Uniform p b R U) (hc : c ≤ b) : Uniform p c R U :=
  ⟨fun ht hz => h.hol (tube_mono hc ht) hz,fun ht hz => h.bound (tube_mono hc ht) hz⟩

lemma widen (h : Uniform p b R U) (hc : R ≤ S) : Uniform p b S U :=
  ⟨h.hol,fun ht hz => (h.bound ht hz).trans hc⟩

lemma positive (h : Uniform p b R U) (hb : 0 < b) : 0 ≤ R :=
  (norm_nonneg _).trans (h.bound (tube_zero hb) (z := 0) (by norm_num))

lemma speeds (h : Uniform p b R U) {d} (hd : 0 < d) (hc : c+d ≤ b) :
    Uniform p c (R/d) (speed U) := by
  have he := h.restrict (le_trans (le_add_of_nonneg_right hd.le) hc)
  refine ⟨fun hs hz => speed_hol (he.hol hs hz),?_⟩
  intro s z hs hz
  rw [← (speed_deriv (he.hol hs hz)).deriv]
  exact cauchy hd fun _ ht => ⟨(speed_deriv (h.hol (tube_loss hc hs ht) hz)).differentiableAt,
    h.bound (tube_loss hc hs ht) hz⟩

lemma eulers (h : Uniform p b R U) {s z} (hs : s ∈ tube b) (hz : ‖z‖ ≤ 1) :
    ‖euler U ((p,s),z)‖ ≤ 3*R := by
  have hz' : ‖z‖ < 2 := by linarith
  have hb : ‖slope U ((p,s),z)‖ ≤ R/(1/2) := by
    rw [← (slope_deriv (h.hol hs hz')).deriv]
    refine cauchy (by norm_num) fun t ht => ?_
    change dist t z ≤ 1/2 at ht
    rw [dist_eq_norm] at ht
    have hv : ‖t‖ < 2 := by linarith [norm_sub_norm_le t z]
    exact ⟨(slope_deriv (h.hol hs hv)).differentiableAt,h.bound hs hv⟩
  unfold euler
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  linarith [mul_le_of_le_one_left (norm_nonneg (slope U ((p,s),z))) hz,h.bound hs hz']

end Uniform

lemma Normal.restrict {p : P} {U : Phase P → ℂ} {b c R : ℝ} (h : Normal p b R U) (hc : c ≤ b) :
    Normal p c R U := ⟨h.toUniform.restrict hc,fun ht => h.slope0 (tube_mono hc ht)⟩

lemma exp_lip {R : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖Complex.exp z-Complex.exp w‖ ≤ Real.exp R*‖z-w‖ := by
  refine (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => Complex.differentiableAt_exp) (fun t ht => ?_)
    (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)
  rw [Complex.deriv_exp]
  exact (Complex.norm_exp_le_exp_norm t).trans (Real.exp_le_exp.mpr (mem_closedBall_zero_iff.mp ht))

namespace Law

variable {L : Law P} {p : P} {b : ℝ} {s z : ℂ} {U V : Phase P → ℂ}

def gain (L : Law P) := 1+2*Real.exp (2*L.size)*(1+4*L.small*L.size)

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma gain_pos (L : Law P) : 0 < L.gain := by
  have := L.spos
  have := L.mpos
  unfold gain
  positivity

variable (h : L.Valid p) (hb : b ≤ L.width) (hp : 0 < b)
  (hu : Uniform p b L.small U) (hv : Uniform p b L.small V) {D : ℝ}
  (hd : Uniform p b D (U-V))
include h hb hp hu hv hd

lemma line_diff (hs : s ∈ tube b) :
    ‖line (L.coeff U) (p,s)-line (L.coeff V) (p,s)‖ ≤ 2*(L.size*D) := by
  have h₁ t := (coeff_good h hb hu (tube_mul_time hs t)).1
  have h₂ t := (coeff_good h hb hv (tube_mul_time hs t)).1
  rw [line,line,← mul_sub,← mean_sub h₁ h₂,← line]
  refine (line_bound (f := L.coeff U-L.coeff V) (fun t => (h₁ t).sub (h₂ t)) ?_).trans
    (mul_le_mul_of_nonneg_right (tube_bound (hb.trans L.wle) hs) (mul_nonneg L.mpos (hd.positive hp)))
  intro t
  have ht := tube_mul_time hs t
  have hz : ‖(0:ℂ)‖ < 2 := by norm_num
  exact (h.deriv_lip (tube_mono hb ht) ((hu.bound ht hz).trans L.small_le)
    ((hv.bound ht hz).trans L.small_le)).trans (mul_le_mul_of_nonneg_left (hd.bound ht hz) L.mpos)

lemma amplitude_diff (hs : s ∈ tube b) :
    ‖L.amplitude U (p,s)-L.amplitude V (p,s)‖ ≤ Real.exp (2*L.size)*(1+4*L.small*L.size)*D := by
  let E := Real.exp (2*L.size)
  have he := (exp_lip (coeff_line h hb hu hs).2 (coeff_line h hb hv hs).2).trans
    (mul_le_mul_of_nonneg_left (line_diff h hb hp hu hv hd hs) (Real.exp_pos _).le)
  have hv' := (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (coeff_line h hb hv hs).2)
  have hz : ‖(1:ℂ)‖ < 2 := by norm_num
  have h₀ : ‖L.initial p-U ((p,0),1)‖ ≤ 2*L.small :=
    (norm_sub_le _ _).trans (by linarith [h.initial_le,hu.bound (tube_zero hp) hz])
  have h₁ : ‖V ((p,0),1)-U ((p,0),1)‖ ≤ D := by rw [norm_sub_rev]; exact hd.bound (tube_zero hp) hz
  let a := Complex.exp (line (L.coeff U) (p,s))
  let b' := Complex.exp (line (L.coeff V) (p,s))
  rw [show L.amplitude U (p,s)-L.amplitude V (p,s) =
    (L.initial p-U ((p,0),1))*(a-b') + (V ((p,0),1)-U ((p,0),1))*b' by unfold amplitude a b'; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  calc
    _ ≤ 2*L.small*(E*(2*(L.size*D))) + D*E :=
      add_le_add (mul_le_mul h₀ he (norm_nonneg _) (mul_nonneg (by norm_num) L.spos.le))
        (mul_le_mul h₁ hv' (norm_nonneg _) (hd.positive hp))
    _ = _ := by unfold E; ring

theorem lift_diff : Uniform p b (L.gain*D) (L.lift U-L.lift V) := by
  refine ⟨fun hs hz => ((lift_uniform h hb hu hp).hol hs hz).sub ((lift_uniform h hb hv hp).hol hs hz),?_⟩
  intro s z hs hz
  rw [show (L.lift U-L.lift V) ((p,s),z) = (U-V) ((p,s),z)+z*(L.amplitude U (p,s)-L.amplitude V (p,s)) by
    simp only [Pi.sub_apply,lift]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (hd.bound hs hz)
    (mul_le_mul hz.le (amplitude_diff h hb hp hu hv hd hs) (norm_nonneg _) (by norm_num))).trans_eq (by unfold gain; ring)

end Law
end Hilbert16.Transfer.Slow


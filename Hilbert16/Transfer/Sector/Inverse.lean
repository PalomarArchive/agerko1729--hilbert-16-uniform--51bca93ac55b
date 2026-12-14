module

public import Hilbert16.Transfer.Sector.Linear
public import Hilbert16.Transfer.Sector.Plane

@[expose] public section

/-! The canonical sectorial inverse of differentiation plus
a nonzero real constant. Both signs use the same sector. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}

namespace Plane
variable (P : Plane) {W B : ℂ → ℝ}


def wave (a : ℝ) (z : ℂ) := Complex.exp (a*z)
def solve (a : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  wave (-a) z * tail (P.direction a) (wave a * f) z

lemma wave_hol (a : ℝ) (z : ℂ) : AnalyticAt ℂ (wave a) z :=
  (analyticAt_const.mul analyticAt_id).cexp

lemma wave_deriv (a : ℝ) (z : ℂ) : HasDerivAt (wave a) (a*wave a z) z := by
  unfold wave
  simpa only [mul_one,mul_comm (Complex.exp _)] using ((hasDerivAt_id' z).const_mul (a:ℂ)).cexp

@[simp] lemma wave_cancel (a : ℝ) (z : ℂ) : wave (-a) z * wave a z = 1 := by
  simp [wave,← Complex.exp_add]

@[simp] lemma wave_norm (a : ℝ) (z : ℂ) : ‖wave a z‖ = Real.exp (a*z.re) := by
  simp [wave,Complex.norm_exp]

structure Slow (a : ℝ) (f : ℂ → ℂ) (W : ℂ → ℝ) : Prop where
  nz : a ≠ 0
  hol : AnalyticOnNhd ℂ f P.region
  cont : ContinuousOn W P.region
  bound : ∀ z ∈ P.region, ∀ t ≥ (0:ℝ), ‖f (path z (P.direction a) t)‖ ≤ W z*Real.exp (t/2)

def loss := 3*(1-Real.exp (-(1/2)))⁻¹
lemma loss_pos : 0 < loss := mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))))

variable {P} (h : P.Slow a f W)
include h

lemma Slow.weight (hz : z ∈ P.region) : 0 ≤ W z := by simpa using (norm_nonneg _).trans (h.bound z hz 0 le_rfl)

lemma Slow.sub (k : P.Slow a g B) : P.Slow a (f-g) (W+B) := by
  refine ⟨h.nz,fun _ hz => (h.hol _ hz).sub (k.hol _ hz),h.cont.add k.cont,fun z hz t ht => ?_⟩
  rw [Pi.sub_apply,Pi.add_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.bound _ hz _ ht) (k.bound _ hz _ ht))

lemma Slow.decay : Decay P.region (P.direction a) (wave a*f) (fun z => Real.exp (a*z.re)*W z) (1/2) := by
  refine ⟨P.isOpen,fun _ hz _ ht => P.move hz a ht,fun _ hz => (wave_hol _ _).mul (h.hol _ hz),by norm_num,
    ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).continuousOn.mul h.cont),fun z hz t ht => ?_⟩
  let w := path z (P.direction a) t
  have hw : a*w.re = a*z.re-t := by
    simp only [w,path,direction,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    field_simp [h.nz]
    ring
  rw [Pi.mul_apply,norm_mul,wave_norm,hw]
  refine (mul_le_mul_of_nonneg_left (h.bound _ hz _ ht) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,mul_comm (Real.exp _) (W z),mul_assoc,← Real.exp_add]
  congr 2; ring

theorem Slow.derivative (hz : z ∈ P.region) :
    HasDerivAt (P.solve a f) (f z-a*P.solve a f z) z := by
  refine ((wave_deriv (-a) z).mul (h.decay.derivative hz)).congr_deriv ?_
  rw [Pi.mul_apply,← mul_assoc (wave _ _),wave_cancel,one_mul,Complex.ofReal_neg]
  unfold solve; ring

lemma Slow.analytic : AnalyticOnNhd ℂ (P.solve a f) P.region :=
  (show DifferentiableOn ℂ _ _ from fun _ hz => (h.derivative hz).differentiableAt.differentiableWithinAt).analyticOnNhd P.isOpen

theorem Slow.estimate (hz : z ∈ P.region) : ‖P.solve a f z‖ ≤ loss/|a| * W z := by
  have hw := h.weight hz
  have hp : 0 ≤ (1-Real.exp (-(1/2)))⁻¹ := by have := loss_pos; unfold loss at this; linarith
  rw [solve,norm_mul,wave_norm]
  refine (mul_le_mul_of_nonneg_left (h.decay.size hz) (Real.exp_pos _).le).trans ?_
  have eq : Real.exp (-a*z.re)*Real.exp (a*z.re)=1 := by simp [← Real.exp_add]
  rw [show Real.exp (-a*z.re)*(‖P.direction a‖*(Real.exp (a*z.re)*W z)*(1-Real.exp (-(1/2)))⁻¹) =
      ‖P.direction a‖*W z*(1-Real.exp (-(1/2)))⁻¹ by
      rw [← mul_assoc,mul_left_comm,← mul_assoc (Real.exp _),eq,one_mul]]
  unfold loss
  rw [mul_div_right_comm,mul_right_comm (3/|a|)]
  gcongr
  exact P.dir_bound a

theorem Slow.subtract (k : P.Slow a g B) (hz : z ∈ P.region) :
    P.solve a (f-g) z = P.solve a f z-P.solve a g z := by
  unfold solve
  rw [mul_sub,h.decay.subtract k.decay hz,mul_sub]

theorem Slow.unique (k : P.Slow a g B) (hg : ∀ z ∈ P.region, HasDerivAt g (f z - a*g z) z)
    (hz : z ∈ P.region) : P.solve a f z = g z := by
  have he (z) (hz : z ∈ P.region) : HasDerivAt (wave a*g) ((wave a*f) z) z := by
    refine ((wave_deriv a z).mul (hg z hz)).congr_deriv ?_
    rw [Pi.mul_apply]; ring
  simp only [solve,h.decay.value k.decay hz he,Pi.mul_apply,← mul_assoc,wave_cancel,one_mul]

end Plane
end Hilbert16.Transfer.Sector


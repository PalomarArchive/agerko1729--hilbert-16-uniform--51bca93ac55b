module

public import Hilbert16.Transfer.Layer.Fixed
public import Hilbert16.Transfer.Slow.Germ

@[expose] public section

/-! Periodic averaging for the two opposing layer variables. -/

noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

abbrev Space (P : Type*) := P × ℂ × ℂ
def flow (q : ℂ) (x : Space P) (t : ℂ) := (x.1,x.2.1*Complex.exp (-q*t),x.2.2*Complex.exp (q*t))
def dir (x : Space P) : Space P := (0,-x.2.1,x.2.2)
def lie (f : Space P → ℂ) (x : Space P) := fderiv ℂ f x (dir x)

def rotate : Space P →L[ℂ] C(Time,Space P) := LinearMap.mkContinuous {
  toFun := fun x => ⟨fun t => (x.1,x.2.1*reverse t,x.2.2*circle t),
    continuous_const.prodMk ((continuous_const.mul reverse.continuous).prodMk (continuous_const.mul circle.continuous))⟩
  map_add' := fun _ _ => ContinuousMap.ext fun _ => by simp [add_mul]
  map_smul' := fun _ _ => ContinuousMap.ext fun _ => by simp [mul_assoc]
} 1 (by
  intro x
  rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  change max ‖x.1‖ (max ‖x.2.1*reverse t‖ ‖x.2.2*circle t‖) ≤ max _ (max _ _)
  rw [norm_mul,norm_mul,reverse_norm,circle_norm,mul_one,mul_one])

lemma rotate_apply (x : Space P) (t : Time) : rotate x t = (x.1,x.2.1*reverse t,x.2.2*circle t) := rfl

lemma flow_rotate (x : Space P) (t : Time) : flow turn x t = rotate x t := by
  rw [rotate_apply,circle,reverse,wave_apply,wave_apply]; rfl

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
@[simp] lemma flow_zero (q : ℂ) (x : Space P) : flow q x 0 = x := by simp [flow]

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
@[simp] lemma flow_turn (x : Space P) : flow turn x 1 = x := by
  simp [flow,turn,Complex.exp_neg,Complex.exp_two_pi_mul_I]

lemma flow_deriv (q : ℂ) (x : Space P) (t : ℂ) :
    HasDerivAt (flow q x) (q • dir (flow q x t)) t := by
  refine ((hasDerivAt_const t x.1).prodMk
    (((((hasDerivAt_id' t).const_mul (-q)).cexp).const_mul x.2.1).prodMk
    ((((hasDerivAt_id' t).const_mul q).cexp).const_mul x.2.2))).congr_deriv ?_
  simp [dir,flow,mul_comm,mul_left_comm]

lemma along {q : ℂ} {x : Space P} {t : ℝ} {f : Space P → ℂ} (h : AnalyticAt ℂ f (flow q x t)) :
    HasDerivAt (fun t : ℝ => f (flow q x t)) (q*lie f (flow q x t)) t := by
  have hv := h.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (flow_deriv q x t)
  exact (hv.comp_of_eq t (ofReal_deriv t) rfl).congr_deriv (by simp [lie])

def read (f : Space P → ℂ) (x : Space P) : Arc := substitute f (rotate x)
def mean (b : Arc) (f : Space P → ℂ) (x : Space P) := integral (b*read f x)
def avg (f : Space P → ℂ) := mean 1 f
def raw (f : Space P → ℂ) := mean (turn • ramp) f
def solve (f : Space P → ℂ) := raw f-avg (raw f)

variable {b : Arc} {f : Space P → ℂ} {x : Space P} (h : ∀ t : Time, AnalyticAt ℂ f (rotate x t))
include h

lemma read_eq (t : Time) : read f x t = f (rotate x t) := substitute_apply (fun t => (h t).continuousAt) t

lemma read_hol : AnalyticAt ℂ (read f) x :=
  (substitution h).1.comp (rotate.analyticAt x)

lemma mean_hol : AnalyticAt ℂ (mean b f) x :=
  (integral.analyticAt _).comp (analyticAt_const.mul (read_hol h))

lemma read_deriv (v : Space P) (t : Time) : fderiv ℂ (read f) x v t = fderiv ℂ f (rotate x t) (rotate v t) := by
  have he := (substitution h).1.differentiableAt.hasFDerivAt.comp x (rotate (P := P)).hasFDerivAt
  change fderiv ℂ (substitute f ∘ rotate) x v t = _
  rw [he.fderiv,ContinuousLinearMap.comp_apply,substitution_deriv h]

lemma mean_deriv (v : Space P) :
    fderiv ℂ (mean b f) x v = integral (b*(fderiv ℂ (read f) x v)) := by
  have hj := (read_hol h).differentiableAt.hasFDerivAt.const_mul b
  have hh := (integral.hasFDerivAt.comp x hj).fderiv
  exact DFunLike.congr_fun hh v

lemma orbit_deriv (t : Time) :
    HasDerivAt (fun s : ℝ => f (flow turn x s)) ((turn • fderiv ℂ (read f) x (dir x)) t) (t:ℝ) := by
  refine (along (q := turn) (x := x) (by rw [flow_rotate]; exact h t)).congr_deriv ?_
  rw [flow_rotate,ContinuousMap.smul_apply,smul_eq_mul,read_deriv h]
  simp [lie,rotate_apply,dir]

lemma avg_lie : lie (avg f) x = 0 := by
  have he := integral_FTC (orbit_deriv h)
  simp only [map_smul,smul_eq_mul,Complex.ofReal_zero,Complex.ofReal_one,flow_zero,flow_turn,sub_self] at he
  rw [lie,avg,mean_deriv h,one_mul]
  exact (mul_eq_zero.mp he).resolve_left turn_ne

lemma raw_lie : lie (raw f) x = f x-avg f x := by
  let g := fun t : ℝ => ((t:ℂ)-1/2)*f (flow turn x t)
  let v := read f x + (turn • ramp)*fderiv ℂ (read f) x (dir x)
  have hd (t : Time) : HasDerivAt g (v t) (t:ℝ) := by
    refine (((ofReal_deriv t).sub_const (1/2)).mul (orbit_deriv h t)).congr_deriv ?_
    rw [flow_rotate,← read_eq h]
    change 1*_ + ramp t*(turn*_) = _ + (turn*ramp t)*_
    ring
  have hh := integral_FTC hd
  simp only [v,g,map_add,Complex.ofReal_zero,Complex.ofReal_one,flow_zero,flow_turn] at hh
  rw [lie,raw,mean_deriv h,avg,mean,one_mul]
  linear_combination hh

end Hilbert16.Transfer.Layer


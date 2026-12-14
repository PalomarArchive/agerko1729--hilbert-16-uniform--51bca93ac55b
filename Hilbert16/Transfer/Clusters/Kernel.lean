module

public import Hilbert16.Transfer.ODE.Resonance

@[expose] public section

/-! Ordered exponential convolutions. Dependence on the slope
and on the terminal clock is entire, including at collisions. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

abbrev Charge := ℝ × ℝ
def value (a : Charge) (c : ℂ) := a.1 + a.2*c

@[simp] lemma value_add (a b : Charge) (c : ℂ) : value (a+b) c = value a c+value b c := by
  simp [value]; ring
@[simp] lemma value_sub (a b : Charge) (c : ℂ) : value (a-b) c = value a c-value b c := by
  simp [value]; ring
@[simp] lemma value_zero (c : ℂ) : value 0 c = 0 := by simp [value]

def source (a : Charge) (f : ℂ × ℂ → ℂ) (w : ℂ × ℂ) := Complex.exp (value a w.1*w.2) * f w

def kernel : List Charge → ℂ × ℂ → ℂ
  | [] => 0
  | a::l => fun w => Complex.exp (-value a w.1*w.2) *
      ((if l = [] then 1 else 0)+line (source a (kernel l)) w)

variable {c z : ℂ} {a b : Charge} {l k : List Charge}

lemma analytic_value (a : Charge) (c : ℂ) : AnalyticAt ℂ (value a) c :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)

lemma analytic_source (a : Charge) {f : ℂ × ℂ → ℂ} {w} (h : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (source a f) w :=
  ((((analytic_value a _).comp analyticAt_fst).mul analyticAt_snd).cexp).mul h

theorem entire (l : List Charge) (w) : AnalyticAt ℂ (kernel l) w := by
  induction l generalizing w with
  | nil => exact analyticAt_const
  | cons a l ih =>
    have he := line_hol (p := w.1) (z := w.2) (fun _ => analytic_source a (ih _))
    exact ((((analytic_value a _).comp analyticAt_fst).neg.mul analyticAt_snd).cexp).mul (analyticAt_const.add he)

@[simp] lemma start (a : Charge) (l) (c) : kernel (a::l) (c,0) = if l = [] then 1 else 0 := by
  simp [kernel,line]

theorem differential (a : Charge) (l) (c z) :
    HasDerivAt (fun z => kernel (a::l) (c,z)) (kernel l (c,z)-value a c*kernel (a::l) (c,z)) z := by
  have hd := line_deriv (p := c) (z := z) (fun _ => analytic_source a (entire l _))
  refine ((((hasDerivAt_id' z).const_mul (-value a c)).cexp).mul
    (hd.const_add (if l=[] then 1 else 0))).congr_deriv ?_
  rw [source,kernel]
  have he : Complex.exp (-value a c*z)*Complex.exp (value a c*z) = 1 := by
    rw [← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]
  linear_combination kernel l (c,z)*he

lemma uniqueness {f g h : ℂ → ℂ} {u : ℂ} (hf : ∀ z, HasDerivAt f (h z-u*f z) z)
    (hg : ∀ z, HasDerivAt g (h z-u*g z) z) (he : f 0 = g 0) (z : ℂ) : f z = g z := by
  let F := fun w => Complex.exp (u*w)*(f w-g w)
  have hd (w : ℂ) : HasDerivAt F 0 w := by
    refine ((((hasDerivAt_id' w).const_mul u).cexp).mul ((hf w).sub (hg w))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have ht := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv) z 0
  simpa [F,he,sub_eq_zero] using ht

@[simp] lemma single (a : Charge) (c z : ℂ) : kernel [a] (c,z) = Complex.exp (-value a c*z) := by
  refine uniqueness (g := fun z => Complex.exp (-value a c*z)) (differential a [] c) (fun z => ?_) (by simp) z
  simpa [kernel,mul_comm] using ((hasDerivAt_id' z).const_mul (-value a c)).cexp

lemma cons_congr (h : value a c = value b c) (hn : l = [] ↔ k = [])
    (he : ∀ z, kernel l (c,z) = kernel k (c,z)) (z : ℂ) : kernel (a::l) (c,z) = kernel (b::k) (c,z) := by
  refine uniqueness (g := fun z => kernel (b::k) (c,z)) (differential a l c) (fun z => ?_) (by simp [hn]) z
  rw [he,h]
  exact differential b k c z

end Hilbert16.Transfer.Cluster


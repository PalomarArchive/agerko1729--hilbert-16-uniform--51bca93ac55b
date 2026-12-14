module

public import Hilbert16.Interior.SceneEnvelope
public import Hilbert16.Interior.SceneCone

@[expose] public section

/-! # The independent slow and fast arguments of an affine logarithmic passage -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Affine
open Dulac Diagonal TwoClock

variable {Q : Type} {m n : ℕ}

abbrev W (Q : Type) (m n : ℕ) := Space (Space Q m) n

def reset (x : W Q m n) : W Q m n := (x.1,0)

def slide (u : Fin m → ℚ) (β : Fin n → ℚ) (x : W Q m n) (s : ℝ) : W Q m n :=
  (monomials u x.1 s,(monomials β x s).2)

def current (u : Fin m → ℚ) (r β : Fin n → ℚ) (x : W Q m n) (t v : ℝ) : W Q m n :=
  (monomials u x.1 v,(joint r β x t v).2)

variable (u : Fin m → ℚ) (r β : Fin n → ℚ) (σ l : ℝ)

theorem current_slide (x : W Q m n) (t v s : ℝ) :
    slide u β (current u r β x t v) s = current u r β x t (v+s) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;>
    simp only [slide,current,monomials,joint,mul_assoc,← Real.exp_add,mul_add,add_assoc]

theorem slide_reset (x : W Q m n) (s : ℝ) :
    slide u β (reset x) s = reset (slide u β x s) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp [slide,reset,monomials]

theorem slide_anchor (a : Q) (s : ℝ) : slide u β ((a,0),0) s = ((a,0),0) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;> simp [slide,monomials]

def kernel (F : W Q m n → ℝ) (x : KernelArg (Space Q m) n) :=
  F (slide u β (x.1,x.2.1) x.2.2)

def args (a : W Q m n) (c s : ℝ) : Info Q m n :=
  let x := slide u β a s
  (x.1,x.2,c)

variable (hr : ∀ i, (r i:ℝ)+(β i:ℝ)*σ*l ≠ 0)

def view (C : Cone m n) (a : Info Q m n) (t : ℝ) : W Q m n :=
  ((a.1.1,C.slow.physical a.1.2 a.2.2 t),C.fast.physical a.2.1 a.2.2 t)

theorem fields (a : W Q m n) (c s t : ℝ) :
    view (cone u r β σ l hr) (args u β a c s) t = current u r β a t (s+σ*c*t) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;>
    simp only [view,cone,args,physical,slide,current,monomials,joint,mul_assoc,← Real.exp_add,
      Pi.zero_apply,Rat.cast_zero,zero_add] <;> congr 2 <;> ring

theorem field_eq (F : W Q m n → ℝ) (a : W Q m n) (c s t v : ℝ) :
    (cone u r β σ l hr).velocity (kernel u β F) (args u β a c s) t (v-σ*c*t-s) =
      F (current u r β a t v)-F (reset (current u r β a t v)) := by
  let x := view (cone u r β σ l hr) (args u β a c s) t
  let z := v-σ*c*t-s
  have he : slide u β x z = current u r β a t v := by
    unfold x
    rw [fields,current_slide,show s+σ*c*t+z = v by unfold z; ring]
  change F (slide u β x z) - F (slide u β (reset x) z) = _
  rw [slide_reset,he]

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem analytic_slide (x : W Q m n × ℝ) : AnalyticAt ℝ (fun x : W Q m n × ℝ => slide u β x.1 x.2) x :=
  ((Collect.analytic_slide u _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)).prod
    (analyticAt_snd.comp (Collect.analytic_slide β _))

theorem analytic_kernel {F : W Q m n → ℝ} {p : Q} (h : AnalyticAt ℝ F ((p,0),0)) :
    AnalyticAt ℝ (kernel u β F) ((p,0),0,0) := by
  let x : KernelArg (Space Q m) n := ((p,0),0,0)
  have he : AnalyticAt ℝ (fun x : KernelArg (Space Q m) n => ((x.1,x.2.1),x.2.2)) x :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
  exact h.comp_of_eq ((analytic_slide u β _).comp he) (slide_anchor u β p 0)

theorem analytic_args (x : (W Q m n × ℝ) × ℝ) :
    AnalyticAt ℝ (fun w : (W Q m n × ℝ) × ℝ => args u β w.1.1 w.1.2 w.2) x := by
  have h := (analytic_slide u β _).comp (((analyticAt_fst.comp (analyticAt_fst (p := x))).prod analyticAt_snd))
  exact (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).prod (analyticAt_snd.comp analyticAt_fst))

end Hilbert16.Interior.Scene.Affine


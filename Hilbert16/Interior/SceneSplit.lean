module

public import Hilbert16.Interior.SceneAffine

@[expose] public section

/-!
# Separating pure state profiles from mixed profiles

Use zero amplitudes in unused slots, so a fixed dimension
works on both sides of the split.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Split
open Dulac Diagonal Hilbert16.Interior.Scene.Affine

variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)

abbrev S := Space A.Q.X A.n
abbrev Y := W A.Q.X A.n A.n
def u (i : Fin A.n) := if A.r i = 0 then A.β i else 1
def r (i : Fin A.n) := if A.r i = 0 then 1 else A.r i
def β (i : Fin A.n) := if A.r i = 0 then 0 else A.β i

theorem slow (i) : u A i ≠ 0 := by
  by_cases h : A.r i = 0 <;> simp [u,h]
  exact (A.powers i).resolve_left (not_not.mpr h)

theorem quick {l : ℝ} (h : ∀ i, A.r i ≠ 0 → (A.r i:ℝ)+(A.β i:ℝ)*l ≠ 0) (i) :
    (r A i:ℝ)+(β A i:ℝ)*l ≠ 0 := by
  by_cases he : A.r i = 0
  · simp [r,β,he]
  simpa [r,β,he] using h i he

def split (a : S A) : Y A :=
  ((a.1,fun i => if A.r i = 0 then a.2 i else 0),fun i => if A.r i = 0 then 0 else a.2 i)
def join (a : Y A) : S A := (a.1.1,a.1.2+a.2)
def target (p : RegularField d) := split A (A.a p)
def current (x : Point (RegularField d)) := split A (A.current x)

theorem joined (a : S A) : join A (split A a) = a := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases h : A.r i = 0 <;> simp [join,split,h]

theorem analytic_join (a : Y A) : AnalyticAt ℝ (join A) a :=
  (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).add analyticAt_snd)

theorem joined_zero (a : S A) : join A (a,0) = a := by simp [join]

theorem fields (a : S A) (t v : ℝ) :
    Affine.current (u A) (r A) (β A) (split A a) t v = split A (joint A.r A.β a t v) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;>
    by_cases h : A.r i = 0 <;> simp [Affine.current,u,r,β,split,monomials,joint,h]

theorem atPoint (x : Point (RegularField d)) :
    Affine.current (u A) (r A) (β A) (target A x.1) (A.t x) (A.v x) = current A x :=
  fields A _ _ _

theorem pure (x : Point (RegularField d)) : monomials (u A) (target A x.1).1 (A.v x) = (current A x).1 :=
  congrArg Prod.fst (atPoint A x)

theorem limit : Tendsto (current A) U.tested (𝓝 ((A.point,0),0)) := by
  have h : Continuous (split A) := by
    refine (continuous_fst.prodMk (continuous_pi fun i => ?_)).prodMk (continuous_pi fun i => ?_) <;>
      split <;> fun_prop
  have hh := h.continuousAt.tendsto.comp A.limit
  have he : split A (A.point,0) = ((A.point,0),0) := by
    refine Prod.ext (Prod.ext rfl (funext fun _ => ?_)) (funext fun _ => ?_) <;> simp [split]
  rw [he] at hh
  exact hh

variable {l : ℚ} {b : S A → ℝ} (D : Correction (u A) l b A.point)

def shift (w : Y A) := slide (u A) (β A) w (D.g w.1)
def recover (w : Y A) := slide (u A) (β A) w (-D.g (D.inv w.1))
def time (x : Point (RegularField d)) := D.time (target A x.1).1 (A.v x)

theorem analytic_recover : AnalyticAt ℝ (recover A D) ((A.point,0),0) :=
  (analytic_slide _ _ _).comp (analyticAt_id.prod
    ((D.analytic_g.comp_of_eq D.analytic_inv D.anchor).comp_of_eq analyticAt_fst rfl).neg)

theorem anchor : recover A D ((A.point,0),0) = ((A.point,0),0) := slide_anchor .. 

theorem undo (w : Y A) (h : D.At w.1) : recover A D (shift A D w) = w := by
  unfold recover
  rw [show (shift A D w).1 = warp (u A) D.g w.1 from rfl,h.left]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;>
    simp [shift,slide,monomials,mul_assoc,← Real.exp_add]

theorem reset_recover (w : Y A) : recover A D (reset w) = reset (recover A D w) :=
  slide_reset (u A) (β A) w (-D.g (D.inv w.1))

theorem shift_limit : Tendsto (fun x => shift A D (current A x)) U.tested (𝓝 ((A.point,0),0)) := by
  have h : AnalyticAt ℝ (shift A D) ((A.point,0),0) :=
    (analytic_slide _ _ _).comp (analyticAt_id.prod (D.analytic_g.comp_of_eq analyticAt_fst rfl))
  have ht := h.continuousAt.tendsto.comp (limit A)
  rw [show shift A D ((A.point,0),0) = ((A.point,0),0) from slide_anchor ..] at ht
  exact ht

theorem shifted (x : Point (RegularField d)) :
    Affine.current (u A) (r A) (β A) (target A x.1) (A.t x) (time A D x) = shift A D (current A x) := by
  unfold time Correction.time shift
  rw [pure,← current_slide,atPoint]

end Hilbert16.Interior.Scene.Split

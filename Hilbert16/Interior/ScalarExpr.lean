module

public import Hilbert16.Interior.ControlRoots

@[expose] public section

/-!
# Differential algebraic expressions on the scalar base

The root constructor permits multiple roots, provided the
polynomial is active and the chosen root is analytic on
a ribbon. Closure under differentiation is proved using
the translated jets.
-/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Scene
open Scalar

variable {α : Type} (U : Generic α)

def Dx (f : ScalarAt α) (z : Line α) := deriv (fun x => f (z.1,x)) z.2

inductive Expr : ScalarAt α → Prop where
  | parameter (c : α → ℂ) : Expr (fun z => c z.1)
  | variableAt : Expr (fun z => (z.2:ℂ))
  | add {f g} : Expr f → Expr g → Expr (f+g)
  | neg {f} : Expr f → Expr (-f)
  | mul {f g} : Expr f → Expr g → Expr (f*g)
  | inv {f} : Expr f → Expr f⁻¹
  | real {f} : Expr f → Expr (fun z => ((f z).re:ℂ))
  | root {f} {m : ℕ} {a : Line α → Coeff m} :
      (∀ i, Expr (fun z => a z i)) → Controlled U f →
      (∀ᶠ z in U.base, a z ≠ 0) → (∀ᶠ z in U.base, poly (a z) (f z) = 0) → Expr f
  | congr {f g} : Expr f → f =ᶠ[U.base] g → Expr g

namespace Expr
variable {U} {f g : ScalarAt α}

theorem control (h : Expr U f) : Controlled U f := by
  induction h with
  | parameter c => exact Controlled.parameter U c
  | variableAt => exact Controlled.basepoint U
  | add _ _ h k => exact h.add k
  | neg _ h => exact h.neg
  | mul _ _ h k => exact h.mul k
  | inv _ h => exact h.inv
  | real _ h => exact h.real
  | root _ h _ _ _ => exact h
  | congr _ he h => exact h.congr he

theorem const (U : Generic α) (c : ℂ) : Expr U (fun _ => c) := parameter (fun _ => c)

theorem sub (h : Expr U f) (k : Expr U g) : Expr U (f-g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem div (h : Expr U f) (k : Expr U g) : Expr U (f/g) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv

theorem pow (h : Expr U f) (n : ℕ) : Expr U (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact const U 1
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem sum {ι : Type} {f : ι → ScalarAt α} (s : Finset ι) (h : ∀ i, Expr U (f i)) :
    Expr U (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const U 0
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem fun_sum {ι : Type} {f : ι → ScalarAt α} (s : Finset ι) (h : ∀ i, Expr U (f i)) :
    Expr U (fun z => ∑ i ∈ s, f i z) :=
  (sum s h).congr (.of_forall fun _ => Finset.sum_apply ..)

variable {m : ℕ} {a : Line α → Coeff m} (ha : ∀ i, Expr U (fun z => a z i))
include ha

theorem eval (h : Expr U f) : Expr U (fun z => poly (a z) (f z)) :=
  fun_sum _ fun i => (ha i).mul (h.pow i.val)

theorem shift (h : Expr U f) (j : Fin (m+1)) : Expr U (fun z => Scalar.shift (a z) (f z) j) :=
  fun_sum _ fun i => ((ha i).mul (const U (i.val.choose j.val))).mul (h.pow (i.val-j.val))

theorem select_root {z : Point α → ℂ} (hn : ∀ᶠ x in U.line, a x ≠ 0)
    (hz : ∀ᶠ x in U.filter, poly (a (project x)) (z x) = 0) :
    ∃ f : ScalarAt α, Expr U f ∧ (∀ᶠ x in U.base, poly (a x) (f x) = 0) ∧
      ∀ᶠ x in U.filter, f (project x) = z x := by
  have hh := fun i => (ha i).control
  obtain ⟨f,hf,he,hh'⟩ := Controlled.select_root hh hn hz
  exact ⟨f,root ha hf (Controlled.lift_active hh hn) he,he,hh'⟩

end Expr
end Hilbert16.Interior.Scene


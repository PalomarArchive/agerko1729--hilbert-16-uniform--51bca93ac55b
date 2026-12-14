module

public import Hilbert16.Interior.Radius

@[expose] public section

/-! # Joint time and state monomials -/

noncomputable section
namespace Hilbert16.Interior.Base

structure BiTerm (α : Type) where
  coefficient : α → ℂ
  time : ℚ
  state : ℤ

namespace BiTerm

variable {α ι : Type}

def eval (T : BiTerm α) (p : α) (τ u : ℝ) : ℂ := T.coefficient p * ↑(τ^(T.time:ℝ)) * (u:ℂ)^T.state

def const (c : ℂ) : BiTerm α := ⟨fun _ => c,0,0⟩
def ofTerm (c : α → ℝ) (t : Term α) (n : ℤ := 0) : BiTerm α :=
  ⟨fun p => t.coefficient p (c p),t.weight,n⟩
def vertical : BiTerm α := ⟨fun _ => 1,0,1⟩
def horizontal : BiTerm α := ⟨fun _ => 1,1,0⟩

def mul (S T : BiTerm α) : BiTerm α := ⟨fun p => S.coefficient p*T.coefficient p,S.time+T.time,S.state+T.state⟩

def div (S T : BiTerm α) : BiTerm α := ⟨fun p => S.coefficient p/T.coefficient p,S.time-T.time,S.state-T.state⟩

def prod (s : Finset ι) (f : ι → BiTerm α) : BiTerm α :=
  ⟨fun p => ∏ i ∈ s, (f i).coefficient p,∑ i ∈ s, (f i).time,∑ i ∈ s, (f i).state⟩

variable (p : α) {τ u : ℝ}

theorem eval_const (c : ℂ) (τ u : ℝ) : (const c).eval p τ u = c := by simp [eval,const]

theorem eval_ofTerm (c : α → ℝ) (t : Term α) (n : ℤ) (τ u : ℝ) :
    (ofTerm c t n).eval p τ u = t.eval p (c p) τ * (u:ℂ)^n := rfl

theorem eval_vertical (τ u : ℝ) : vertical.eval p τ u = u := by simp [eval,vertical]

theorem eval_horizontal (τ u : ℝ) : horizontal.eval p τ u = τ := by simp [eval,horizontal]

theorem eval_mul (ht : 0 < τ) (hu : 0 < u) (S T : BiTerm α) :
    (S.mul T).eval p τ u = S.eval p τ u * T.eval p τ u := by
  have he : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  simp only [eval,mul,Rat.cast_add,Real.rpow_add ht,Complex.ofReal_mul,zpow_add₀ he]
  ring

theorem eval_div (ht : 0 < τ) (hu : 0 < u) (S T : BiTerm α) :
    (S.div T).eval p τ u = S.eval p τ u / T.eval p τ u := by
  have he : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  simp only [eval,div,Rat.cast_sub,Real.rpow_sub ht,Complex.ofReal_div,zpow_sub₀ he,div_mul_div_comm]

theorem eval_prod (ht : 0 < τ) (hu : 0 < u) (s : Finset ι) (f : ι → BiTerm α) :
    (prod s f).eval p τ u = ∏ i ∈ s, (f i).eval p τ u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prod,eval]
  | insert i s hi ih =>
    have he : prod (insert i s) f = (f i).mul (prod s f) := by simp [prod,mul,hi]
    rw [he,eval_mul p ht hu,ih,Finset.prod_insert hi]

end BiTerm
end Hilbert16.Interior.Base


module

public import Hilbert16.Transfer.Clusters.Kernel

@[expose] public section

/-! Symmetry and exact deletion identities for entire clusters. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}

theorem delete (a b : Charge) (l : List Charge) (c z : ℂ) :
    (value b c-value a c)*kernel (a::b::l) (c,z) = kernel (a::l) (c,z)-kernel (b::l) (c,z) := by
  let u := value b c-value a c
  let f := fun z => u*kernel (a::b::l) (c,z)
  let g := fun z => kernel (a::l) (c,z)-kernel (b::l) (c,z)
  let h := fun z => u*kernel (b::l) (c,z)
  have hf (z) : HasDerivAt f (h z-value a c*f z) z := by
    exact ((differential a (b::l) c z).const_mul u).congr_deriv (by unfold h f; ring)
  have hg (z) : HasDerivAt g (h z-value a c*g z) z := by
    exact ((differential a l c z).sub (differential b l c z)).congr_deriv (by unfold h g u; ring)
  exact uniqueness hf hg (by simp [f,g]) z

theorem swap (a b : Charge) (l : List Charge) (c z : ℂ) :
    kernel (a::b::l) (c,z) = kernel (b::a::l) (c,z) := by
  rcases eq_or_ne (value b c) (value a c) with h|h
  · exact cons_congr h.symm (by simp) (fun w => cons_congr h Iff.rfl (fun _ => rfl) w) z
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination delete a b l c z + delete b a l c z

theorem perm (h : l.Perm k) (c z : ℂ) : kernel l (c,z) = kernel k (c,z) := by
  induction h generalizing z with
  | nil => rfl
  | cons a h ih => exact cons_congr rfl (by rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,h.length_eq]) ih z
  | swap => exact swap _ _ _ _ _
  | trans _ _ ih hk => exact (ih z).trans (hk z)

theorem shift (l : List Charge) (a : Charge) (c z : ℂ) :
    kernel (l.map (·+a)) (c,z) = Complex.exp (-value a c*z)*kernel l (c,z) := by
  induction l generalizing z with
  | nil => simp [kernel]
  | cons b l ih =>
    let g := fun t => Complex.exp (-value a c*t)*kernel (b::l) (c,t)
    apply uniqueness (g := g) (differential (b+a) (l.map (·+a)) c) (fun t => ?_) (by simp [g]) z
    refine ((((hasDerivAt_id' t).const_mul (-value a c)).cexp.mul (differential b l c t))).congr_deriv ?_
    dsimp only [g]
    rw [ih,value_add]
    ring

theorem repeated (a : Charge) (m : ℕ) (c z : ℂ) :
    kernel (List.replicate (m+1) a) (c,z) = Complex.exp (-value a c*z)*z^m / m.factorial := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    let g := fun t => Complex.exp (-value a c*t)*t^(m+1) / (m+1).factorial
    rw [List.replicate_succ]
    refine uniqueness (g := g) (differential a (List.replicate (m+1) a) c)
      (fun t => ?_) (by simp [g]) z
    refine (((((hasDerivAt_id' t).const_mul (-value a c)).cexp.mul ((hasDerivAt_id' t).pow (m+1))).div_const _)).congr_deriv ?_
    simp only [g,ih,Pi.pow_apply,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
    have h₁ : (↑(m+1):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h₂ : (m.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp
    ring

end Hilbert16.Transfer.Cluster


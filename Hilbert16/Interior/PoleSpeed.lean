module

public import Hilbert16.Interior.PoleBranch

@[expose] public section

/-!
# Velocity of a pole with locally constant multiplicity

At a multiple pole differentiate the last identically
vanishing translated coefficient. This gives a rational
expression without division by the first derivative of
the original polynomial.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Poles
open Scalar Base

variable {m : ℕ} {a b : ℝ → Coeff m} {k : Fin (m+1)} {I : Set ℝ}

private theorem coefficient_identity (i j : ℕ) :
    i.choose j * (i-j) = i.choose (j+1)*(j+1) := by
  cases i with
  | zero => simp
  | succ i =>
    rw [← Nat.choose_mul_succ_eq,mul_comm,Nat.add_one_mul_choose_eq]

theorem derivative_shift {x : ℝ} {da : Coeff m} {z : ℝ → ℂ} {v : ℂ}
    (ha : ∀ i, HasDerivAt (fun x => a x i) (da i) x) (hz : HasDerivAt z v x)
    (j : Fin m) :
    HasDerivAt (fun x => shift (a x) (z x) j.castSucc)
      (shift da (z x) j.castSucc + (j.succ.val:ℂ)*shift (a x) (z x) j.succ*v) x := by
  have ht (i : Fin (m+1)) := ((ha i).mul_const (i.val.choose j.val:ℂ)).mul (hz.pow (i.val-j.val))
  have he (i : Fin (m+1)) :
      (a x i*(i.val.choose j.val:ℂ))*((↑(i.val-j.val):ℂ)*z x^(i.val-j.val-1)*v) =
        (j.succ.val:ℂ)*(a x i*(i.val.choose j.succ.val:ℂ)*z x^(i.val-j.succ.val))*v := by
    have hu : (i.val.choose j.val:ℂ)*(↑(i.val-j.val):ℂ) =
        (i.val.choose j.succ.val:ℂ)*(j.succ.val:ℂ) := by
      exact_mod_cast coefficient_identity i.val j.val
    rw [show i.val-j.val-1 = i.val-j.succ.val by simp [Nat.sub_sub]]
    linear_combination a x i*z x^(i.val-j.succ.val)*v*hu
  simp only [shift,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  rw [← he]
  exact ht i

def speed (a da : Coeff m) (z : ℂ) (j : Fin m) :=
  -shift da z j.castSucc/((j.succ.val:ℂ)*shift a z j.succ)

def Slope (a da : Coeff m) (z v : ℂ) := v = 0 ∨ ∃ j, v = speed a da z j

private theorem preceding (a : Coeff m) (h : a ≠ 0) (he : a 0 = 0) :
    ∃ j : Fin m, a j.castSucc = 0 ∧ a j.succ ≠ 0 := by
  by_contra! hn
  apply h
  funext i
  exact Fin.induction he (fun j hj => hn _ hj) i

theorem Motion.slope (h : Motion a b k I) (ho : IsOpen I) {x : ℝ} (hx : x ∈ I)
    {da : Coeff m} (ha : ∀ i, HasDerivAt (fun x => a x i) (da i) x) (i : Fin (m+1)) :
    Slope (a x) da (b x i) (deriv (fun t => b t i) x) := by
  by_cases hi : i < k
  swap
  · have he : (fun t => b t i) =ᶠ[𝓝 x] (fun _ => 0) :=
      (ho.eventually_mem hx).mono fun t ht => (h.factor _ ht).pad _ (le_of_not_gt hi)
    exact Or.inl (he.deriv_eq.trans (deriv_const ..))
  have hk := h.factor _ hx
  have hn : a x ≠ 0 := fun h => hk.nonzero (congrFun h k)
  have hh : shift (a x) (b x i) 0 = 0 := by simpa [shift,poly] using hk.root hi
  obtain ⟨j,h₀,h₁⟩ := preceding _ (shift_nonzero hn _) hh
  have he : (fun t => shift (a t) (b t i) j.castSucc) =ᶠ[𝓝 x] (fun _ => 0) :=
    (ho.eventually_mem hx).mono fun _ ht => (h.jet i j.castSucc _ hx _ ht).mp h₀
  have hv := derivative_shift ha (analytic_project (h.analytic _ hx) i).differentiableAt.hasDerivAt j
  have heq := hv.deriv.symm.trans (he.deriv_eq.trans (deriv_const ..))
  refine Or.inr ⟨j,(eq_div_iff (mul_ne_zero ?_ h₁)).mpr ?_⟩
  · exact_mod_cast (show j.succ.val ≠ 0 by simp)
  linear_combination heq

theorem slope_mem {α X : Type} {F : Setting α X} {a da : X → Coeff m} {z v : X → ℂ}
    (ha : ∀ i, (fun x => a x i) ∈ ring F) (hd : ∀ i, (fun x => da x i) ∈ ring F)
    (hz : z ∈ ring F) (hv : ∀ᶠ x in F.filter, Slope (a x) (da x) (z x) (v x)) : v ∈ ring F := by
  rcases Ultrafilter.eventually_or.mp hv with h|h
  · exact congr_mem (ring F).zero_mem (h.mono fun _ h => h.symm)
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp h
  have hs : (fun x => speed (a x) (da x) (z x) j) ∈ ring F :=
    div_mem ((ring F).neg_mem (shift_mem hd hz j.castSucc))
      ((ring F).mul_mem (natCast_mem _ j.succ.val) (shift_mem ha hz j.succ))
  exact congr_mem hs (hj.mono fun _ h => h.symm)

end Hilbert16.Interior.Poles


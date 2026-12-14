module

public import Hilbert16.Interior.ScalarExpr

@[expose] public section

/-! # Closure of local algebraic expressions under scalar differentiation -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Expr
open Scalar

variable {α : Type} {U : Generic α} {f g : ScalarAt α} {m : ℕ} {a : Line α → Coeff m}

theorem hasDeriv (h : Expr U f) :
    ∀ᶠ z in U.base, HasDerivAt (fun x => f (z.1,x)) (Dx f z) z.2 :=
  h.control.analytic.mono fun _ h => h.differentiableAt.hasDerivAt

theorem dx_congr (h : f =ᶠ[U.base] g) : Dx f =ᶠ[U.base] Dx g :=
  (U.near h).mono fun _ he => Filter.EventuallyEq.deriv_eq he

private theorem order (ha : ∀ i, Expr U (fun z => a z i)) (hf : Expr U f)
    (hn : ∀ᶠ z in U.base, a z ≠ 0) (he : ∀ᶠ z in U.base, poly (a z) (f z) = 0) :
    ∃ j : Fin m, ∀ᶠ z in U.base, Scalar.shift (a z) (f z) j.castSucc = 0 ∧
      Scalar.shift (a z) (f z) j.succ ≠ 0 := by
  have hh : ∀ᶠ z in U.line, ∃ j : Fin m, Scalar.shift (a z) (f z) j.castSucc = 0 ∧
      Scalar.shift (a z) (f z) j.succ ≠ 0 := by
    filter_upwards [hn.filter_mono U.line_le,he.filter_mono U.line_le] with z hn he
    by_contra! h
    have h₀ : Scalar.shift (a z) (f z) 0 = 0 := by simpa [Scalar.shift,poly] using he
    apply shift_nonzero hn (f z)
    funext i
    exact Fin.induction h₀ (fun j hj => h j hj) i
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hh
  exact ⟨j,((shift ha hf j.castSucc).control.lift_zero (hj.mono fun _ h => h.1)).and
    ((shift ha hf j.succ).control.lift_ne (hj.mono fun _ h => h.2))⟩

theorem root_derivative (ha : ∀ i, Expr U (fun z => a z i)) (hf : Expr U f)
    (hn : ∀ᶠ z in U.base, a z ≠ 0) (he : ∀ᶠ z in U.base, poly (a z) (f z) = 0)
    (hd : ∀ i, Expr U (Dx (fun z => a z i))) : Expr U (Dx f) := by
  obtain ⟨j,hj⟩ := order ha hf hn he
  let d := fun z i => Dx (fun z => a z i) z
  have hk : Expr U (fun z => Poles.speed (a z) (d z) (f z) j) :=
    (shift (a := d) hd hf j.castSucc).neg.div ((const U (j.succ.val:ℂ)).mul (shift ha hf j.succ))
  refine hk.congr ?_
  have hv := eventually_all.mpr fun i => (ha i).hasDeriv
  filter_upwards [U.near (hj.mono fun _ h => h.1),hj,hv,hf.hasDeriv] with z h₀ h hd hv
  have hh := Poles.derivative_shift (a := fun x => a (z.1,x)) (da := d z) hd hv j
  have h₁ := hh.deriv.symm.trans ((Filter.EventuallyEq.deriv_eq h₀).trans (deriv_const ..))
  have hp : (j.succ.val:ℂ) ≠ 0 := by exact_mod_cast (show j.succ.val ≠ 0 by simp)
  apply Eq.symm
  refine (eq_div_iff (mul_ne_zero hp h.2)).mpr ?_
  linear_combination h₁

theorem derivative (h : Expr U f) : Expr U (Dx f) := by
  induction h with
  | parameter c =>
    exact (const U 0).congr (.of_forall fun z => (deriv_const z.2 (c z.1)).symm)
  | variableAt =>
    exact (const U 1).congr (.of_forall fun _ => (Complex.ofRealCLM.hasDerivAt.deriv).symm)
  | add h g ih ig =>
    refine (ih.add ig).congr ?_
    exact (h.hasDeriv.and g.hasDeriv).mono fun _ he => (he.1.add he.2).deriv.symm
  | neg h ih => exact ih.neg.congr (h.hasDeriv.mono fun _ h => h.neg.deriv.symm)
  | mul h g ih ig =>
    refine ((ih.mul g).add (h.mul ig)).congr ?_
    exact (h.hasDeriv.and g.hasDeriv).mono fun _ he => (he.1.mul he.2).deriv.symm
  | @inv f h ih =>
    rcases h.control.zero_or with he|he
    · have h₀ : f⁻¹ =ᶠ[U.base] (fun _ => 0) := he.mono fun _ h => by simp [h]
      exact (const U 0).congr ((dx_congr h₀).mono fun _ h => by simpa [Dx] using h.symm)
    refine (ih.neg.div (h.pow 2)).congr ?_
    exact (h.hasDeriv.and he).mono fun _ h => (h.1.inv h.2).deriv.symm
  | real h ih =>
    refine ih.real.congr ?_
    exact h.hasDeriv.mono fun _ h => ((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp_hasDerivAt _ h).deriv.symm
  | root ha hf hn he hd => exact root_derivative ha (root ha hf hn he) hn he hd
  | congr _ he ih => exact ih.congr (dx_congr he)

end Hilbert16.Interior.Scene.Expr

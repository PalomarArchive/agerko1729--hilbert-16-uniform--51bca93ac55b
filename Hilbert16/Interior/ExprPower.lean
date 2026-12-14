module

public import Hilbert16.Interior.ScalarExpr

@[expose] public section

/-! # Rational powers in differential algebraic expressions -/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Scene.Expr
open Scalar Base

variable {α : Type} {U : Generic α} {f g : ScalarAt α}

theorem lift_eq (h : Expr U f) (k : Expr U g) (he : f =ᶠ[U.line] g) : f =ᶠ[U.base] g :=
  ((h.sub k).control.lift_zero (he.mono fun _ h => sub_eq_zero.mpr h)).mono fun _ h => sub_eq_zero.mp h

theorem zpow (h : Expr U f) (n : ℤ) : Expr U (fun z => f z^n) := by
  cases n with
  | ofNat n => exact h.pow n
  | negSucc n => exact (h.pow (n+1)).inv

theorem of_pow (h : Controlled U f) {n : ℕ} (hn : 0 < n) (g : Expr U (fun z => f z^n)) :
    Expr U f := by
  have h₀ : Fin.last n ≠ 0 := by intro h; have := congrArg Fin.val h; simpa using hn.ne' this
  let a : Line α → Coeff n := fun z j => (if j = Fin.last n then 1 else 0)-(if j = 0 then f z^n else 0)
  refine root (a := a) (fun i => ?_) h (.of_forall fun z => ?_) (.of_forall fun z => ?_)
  · have he : Expr U (fun z => if i = 0 then f z^n else 0) := by split; exact g; exact const U 0
    exact (const U (if i = Fin.last n then 1 else 0)).sub he
  · intro he
    have := congrFun he (Fin.last n)
    simp [a,h₀] at this
  simp [poly,a,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem norm (h : Expr U f) : Expr U (fun z => (‖f z‖:ℂ)) := by
  have hc : Controlled U (fun z => (‖f z‖:ℂ)) := by simpa [power] using h.control.absPower 1
  have hi : Expr U (fun z => ((f z).im:ℂ)) :=
    (h.mul (const U (-Complex.I))).real.congr (.of_forall fun _ => by simp [Complex.mul_re])
  refine of_pow hc (n := 2) (by norm_num) (((h.real.mul h.real).add (hi.mul hi)).congr (.of_forall fun z => ?_))
  simp only [Pi.add_apply,Pi.mul_apply,← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_pow,Complex.sq_norm]
  rfl

theorem absPower (h : Expr U f) (q : ℚ) : Expr U (fun z => power q (f z)) := by
  refine of_pow (h.control.absPower q) q.den_pos ((h.norm.zpow q.num).congr (.of_forall fun z => ?_))
  have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  simp only [power,← Complex.ofReal_pow,← Complex.ofReal_zpow,
    ← Real.rpow_mul_natCast (norm_nonneg _),Rat.cast_def,div_mul_cancel₀ _ hn,Real.rpow_intCast]

theorem offset (U : Generic α) (c : α → ℝ) : Expr U (fun z => (↑(z.2-c z.1):ℂ)) :=
  (variableAt.sub (parameter (fun p => (c p:ℂ)))).congr (.of_forall fun _ => by simp)

theorem term (U : Generic α) (c : α → ℝ) (t : Term α) :
    Expr U (fun z => t.eval z.1 (c z.1) |z.2-c z.1|) := by
  have he := (offset U c).absPower t.weight
  refine ((parameter (fun p => t.coefficient p (c p))).mul he).congr (.of_forall fun _ => ?_)
  simp only [Pi.mul_apply,power,Complex.norm_real,Real.norm_eq_abs,Term.eval]

end Hilbert16.Interior.Scene.Expr


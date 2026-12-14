module

public import Hilbert16.Interior.SceneKernel

@[expose] public section

/-! # Dominant Laurent powers with vanishing relative profiles -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Scalar Dulac

variable {α : Type} {U : Generic α} {V : α → Plane → Plane} {m : ℕ}
  {a : Line α → Coeff m} {D : Coordinate U} {i : Fin (m+1)}

def extra (a : Coeff m) (i k : Fin (m+1)) := if k = i then 0 else a k/a i
def exponent (i k : Fin (m+1)) := (k.val:ℤ)-i.val
def relative (a : Coeff m) (i k : Fin (m+1)) (u : ℂ) := extra a i k*u^(exponent i k)
def correction (a : Coeff m) (i : Fin (m+1)) (u : ℂ) := 1+∑ k, relative a i k u

theorem expr_extra (ha : ∀ k, Expr U (fun z => a z k)) (i k) : Expr U (fun z => extra (a z) i k) := by
  unfold extra
  split
  · exact Expr.const U 0
  exact (ha k).div (ha i)

theorem relative_eq (a : Coeff m) (i k : Fin (m+1)) (hk : k ≠ i) {u : ℂ} (hu : u ≠ 0) :
    relative a i k u = dilate a u k / dilate a u i := by
  simp only [relative,extra,ite_eq_right hk,exponent,zpow_sub₀ hu,zpow_natCast,dilate,div_mul_div_comm]

theorem poly_correct (a : Coeff m) (i : Fin (m+1)) (hi : a i ≠ 0) {u : ℂ} (hu : u ≠ 0) :
    poly a u = dilate a u i * correction a i u := by
  have hn : dilate a u i ≠ 0 := mul_ne_zero hi (pow_ne_zero _ hu)
  have he (k) : dilate a u k = (if k = i then dilate a u i else 0) + dilate a u i*relative a i k u := by
    by_cases h : k = i
    · simp [h,relative,extra]
    simp only [ite_eq_right h,zero_add,relative_eq a i k h hu,mul_div_cancel₀ _ hn]
  change ∑ k, dilate a u k = _
  rw [Finset.sum_congr rfl (fun k _ => he k),Finset.sum_add_distrib,← Finset.mul_sum]
  simp [correction,mul_add]

namespace Dominant
variable (h : Dominant D a i) (ha : ∀ k, Expr U (fun z => a z k))
include h ha

theorem small (k : Fin (m+1)) :
    Tendsto (fun x => relative (a (project x)) i k (D.sample x)) U.tested (𝓝 0) := by
  have he : Track U (fun x => relative (a (project x)) i k (D.sample x)) := by
    have hv := (expr_extra ha i k).control.trace.track.cmul ((D.track.zpow (exponent i k)).cast)
    convert hv using 1
    ext x
    simp only [relative,Pi.mul_apply,Function.comp_apply,Complex.ofReal_zpow]
  refine he.lift_complex ?_
  by_cases hk : k = i
  · simp only [relative,extra,ite_eq_left hk,zero_mul]; exact tendsto_const_nhds
  refine (h.2 k hk).congr' (D.nonzero.mono fun x hx => ?_)
  exact (relative_eq _ _ _ hk (Complex.ofReal_ne_zero.mpr hx)).symm

theorem unit_limit :
    Tendsto (fun x => correction (a (project x)) i (D.sample x)) U.tested (𝓝 1) := by
  have he := tendsto_finsetSum Finset.univ (fun k _ => h.small ha k)
  simpa only [Finset.sum_const_zero,add_zero,correction] using he.const_add 1

theorem valid : ∀ᶠ x in U.tested, poly (a (project x)) (D.sample x) ≠ 0 := by
  filter_upwards [(h.unit_limit ha).eventually_ne one_ne_zero,U.from_base.eventually h.1,D.nz] with x he hi hn
  have hv := Complex.ofReal_ne_zero.mpr hn
  rw [poly_correct _ _ hi hv]
  exact mul_ne_zero (mul_ne_zero hi (pow_ne_zero _ hv)) he

end Dominant

namespace Monomial
variable (W : Monomial U V)

def cost (z : Line α) := W.A.baseGain z*W.A.num z W.i/W.A.den z W.k
def power := exponent W.k W.i-1

theorem expr_cost : Expr U W.cost :=
  ((W.A.hg.div W.A.clock.expr_offset.expr).mul (W.A.hn _)).div (W.A.hd _)

theorem cost_ne : ∀ᶠ z in U.base, W.cost z ≠ 0 := by
  filter_upwards [W.A.baseGain_ne,W.hn.1,W.hd.1] with x hg hn hd
  exact div_ne_zero (mul_ne_zero hg hn) hd

theorem relative_value :
    ∀ᶠ x in U.tested, let z := project x; let u := W.A.state.sample x
      W.A.value z u / (u*W.A.clock.offset z:ℝ) =
        W.cost z*(u:ℂ)^W.power * (correction (W.A.num z) W.i u / correction (W.A.den z) W.k u) := by
  filter_upwards [U.from_base.eventually W.hn.1,U.from_base.eventually W.hd.1,W.A.state.nz] with x hn hd hu
  have he := Complex.ofReal_ne_zero.mpr hu
  simp only [Field.value,poly_correct _ _ hn he,poly_correct _ _ hd he,cost,Field.baseGain,power,
    exponent,zpow_sub₀ he,zpow_natCast,zpow_one,Complex.ofReal_mul,dilate,div_eq_mul_inv,mul_inv_rev]
  ring

end Monomial
end Hilbert16.Interior.Scene


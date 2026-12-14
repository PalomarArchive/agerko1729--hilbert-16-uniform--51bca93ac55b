module

public import Hilbert16.Interior.LinkActionTime

@[expose] public section

/-! # Powers and pure exponential layers on the corrected interval -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive

def height (y : Plane) (e : Bool) := if e then 0 else Real.log (1+y.1)
def power (e : Bool) (b : ℝ) (y : Plane) (t : ℝ) := Real.exp (b*(turn y t-height y e))
def inner (up e : Bool) := if up then e else !e
def weights {n : ℕ} (E : Profile n) (up : Bool) (i : Fin n) := rate (inner up (E.endAt i)) (E.r i)
def values {n : ℕ} (E : Profile n) (up : Bool) (β a : Amplitudes n) (y : Plane) (t : ℝ) (i : Fin n) :=
  a i*power (inner up (E.endAt i)) (β i) y (side up t)
def four {n : ℕ} (E : Profile n) : Profile n :=
  ⟨E.endAt,fun i => 4*E.r i,fun i => mul_pos (by norm_num) (E.positive i)⟩

variable {v : Params} (h : Strict v) {n : ℕ} (E : Profile n)
namespace Strict
include h

theorem sum_eq : 1 + (params v).1 = corrected v/lower v := by
  unfold params length
  rw [sub_div,div_self h.pos.ne']; ring

theorem log_anchor (e : Bool) (t : ℝ) :
    Real.log (atTime v t/anchor e v) = turn (params v) t - height (params v) e := by
  cases e
  · simp only [anchor,height,Bool.false_eq_true,↓reduceIte,h.sum_eq,atTime,stretch]
    have hc := (h.pos.trans h.lt).ne'
    rw [Real.log_div (mul_ne_zero h.pos.ne' (Real.exp_ne_zero _)) hc,Real.log_div hc h.pos.ne',
      Real.log_mul h.pos.ne' (Real.exp_ne_zero _),Real.log_exp]
    ring
  simp [anchor,height,atTime,stretch,h.pos.ne']

theorem fast_eq (e : Bool) (r b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fast e r b v (atTime v t) = Interior.layer e (4*r) (length v) t * power e b (params v) t := by
  simp only [fast,exponent,h.log_anchor,h.clock_eq ht,Interior.layer,power,← Real.exp_add]
  congr 1
  cases e <;> simp only [rate,anchor,side,length,Bool.false_eq_true,↓reduceIte] <;> ring

theorem slow_eq (a : Amplitudes n) {t : ℝ} (ht : 0 ≤ t) :
    powers E a v (atTime v t) = values E true (weights E true) a (params v) t := by
  funext i
  simp [powers,Additive.slow,h.fast_eq _ _ _ ht,Interior.layer,values,weights,inner,side]

theorem quick_eq (β a : Amplitudes n) {t : ℝ} (ht : 0 ≤ t) :
    quick E β a v (atTime v t) =
      values E true β ((four E).val a (length v) t) (params v) t := by
  funext i
  simp only [quick,h.fast_eq _ _ _ ht,values,Profile.val,four,inner,side,↓reduceIte,mul_assoc]

theorem rescaled (up : Bool) (a : Amplitudes n) (t : ℝ) :
    E.val (Additive.rescale E up v a) (span v) (logTime v up t) =
      values E up (weights E up) a (params v) t := by
  have he := h.log_anchor false 1
  rw [h.lift_one,total h.toCorner] at he
  change Real.log (upper v/corrected v) = span v - height (params v) false at he
  funext i
  simp only [Profile.val,Interior.layer,Additive.rescale,endUnit,he,values,power,weights,inner,logTime]
  cases up <;> cases E.endAt i <;>
    simp only [Bool.false_eq_true,Bool.true_eq_false,Bool.not_true,Bool.not_false,↓reduceIte,
      side,height,rate,mul_assoc,← Real.exp_add] <;> congr 2 <;> field_simp [h.span_pos.ne'] <;> ring

end Strict
end Hilbert16.Interior.Links.Action

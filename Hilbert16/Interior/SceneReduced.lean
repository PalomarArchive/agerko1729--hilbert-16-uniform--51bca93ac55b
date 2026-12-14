module

public import Hilbert16.Interior.SceneChild

@[expose] public section

/-! # The limiting numerator before the Euler scale correction -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar

variable {m : ℕ}

def ones (m : ℕ) : Coeff m := fun k => if k = 0 then 1 else 0

@[simp] theorem poly_ones (y : ℂ) : poly (ones m) y = 1 := by simp [poly,ones,ite_mul]

theorem dilate_origin {d : Coeff m} (hd : d 0 = 1) : dilate d 0 = ones m := by
  funext k
  by_cases h : k = 0
  · simp [dilate,ones,h,hd]
  simp [dilate,ones,h,zero_pow (show k.val ≠ 0 by simpa using h)]

structure Reduced (a : Coeff m) (j : Fin m) : Prop extends Leading a j.succ where
  penultimate : a j.castSucc = 0
  lower : ∃ k, k < j.succ ∧ a k ≠ 0

namespace Field.Inner

variable {α : Type} {U : Generic α} {A : Field U m} {b : ScalarAt α} {j : Fin m}
  (S : A.Inner b j) (D : A.Depressed j)

include D in
theorem den_limit : Tendsto S.den U.line (𝓝 (ones m)) := by
  rw [← dilate_origin D.denominator]
  have h : Continuous (fun w : Coeff m × ℂ => dilate w.1 w.2) := by unfold dilate; fun_prop
  exact h.continuousAt.tendsto.comp (D.den_limit.prodMk_nhds (Complex.continuous_ofReal.continuousAt.tendsto.comp S.small))

def target (k : Fin (m+1)) := if h : k < j.succ then S.coeff ⟨k,h⟩ else if k = j.succ then D.n k else 0

theorem target_lower (k : Lower j) : S.target D k.val = S.coeff k := by simp [target,k.property]

theorem reduced (hj : 0 < j.val) : Reduced (S.target D) j := by
  refine ⟨⟨fun k h => by simp [target,h.not_gt,h.ne'],by simpa [target] using D.order.active⟩,?_,?_⟩
  · have h := S.limit (before j)
    have hl : j.castSucc ≠ 0 := fun he => hj.ne' (congrArg Fin.val he)
    rw [show j.castSucc = (before j).val from rfl,S.target_lower D]
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [D.exact_at.filter_mono U.line_le] with z he
    simp only [low,before,hl,↓reduceIte,he.2.2,zero_div]
  obtain ⟨k,hk⟩ := S.active
  exact ⟨k.val,k.property,by rw [S.target_lower D]; exact hk⟩

theorem origin_limit : Tendsto (fun z => b z/(S.scale.s z:ℂ)^(j.val+1)) U.line (𝓝 (S.coeff (start j))) := by
  simpa only [low,start,gap,↓reduceIte,Fin.val_zero,Nat.sub_zero] using S.limit (start j)

theorem term_limit {k : Fin (m+1)} (hk : k ≠ 0) :
    Tendsto (fun z => ((S.scale.s z:ℂ)^(j.val+1))⁻¹ * dilate (A.num z) (S.scale.s z) k)
      U.line (𝓝 (S.target D k)) := by
  have hn := S.scale.active.filter_mono U.line_le
  by_cases h : k < j.succ
  · rw [target,dite_eq_left h]
    refine (S.limit ⟨k,h⟩).congr' ?_
    filter_upwards [hn] with z hn
    have hn' := Complex.ofReal_ne_zero.mpr hn
    simp only [low,ite_eq_right hk,gap,dilate]
    rw [pow_sub₀ _ hn' (show k.val ≤ j.val+1 from h.le)]
    field_simp
  have he := (tendsto_pi_nhds.mp D.num_limit k).mul
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp S.small).pow (k.val-(j.val+1)))
  have hl : D.n k * (↑(0:ℝ):ℂ)^(k.val-(j.val+1)) = S.target D k := by
    rcases eq_or_lt_of_le (le_of_not_gt h) with rfl|hl
    · simp [target]
    simp [target,hl.not_gt,hl.ne',zero_pow (show k.val-(j.val+1) ≠ 0 from Nat.sub_ne_zero_of_lt hl)]
  rw [hl] at he
  refine he.congr' ?_
  filter_upwards [hn] with z hn
  have hn' := Complex.ofReal_ne_zero.mpr hn
  simp only [Function.comp_apply,dilate,pow_sub₀ _ hn' (show j.val+1 ≤ k.val from le_of_not_gt h)]
  ring

theorem num_limit : Tendsto S.num U.line (𝓝 (S.target D)) := by
  refine tendsto_pi_nhds.mpr fun k => ?_
  by_cases hk : k = 0
  · subst k
    rw [show (0 : Fin (m+1)) = (start j).val from rfl,S.target_lower D]
    refine S.origin_limit.congr' ?_
    filter_upwards [D.exact_at.filter_mono U.line_le] with z h
    simp [start,num,den,dilate,h.1,h.2.1]
  have he := (S.origin_limit.mul (tendsto_pi_nhds.mp (S.den_limit D) k)).add (S.term_limit D hk)
  simp only [ones,ite_eq_right hk,mul_zero,zero_add] at he
  exact he

include D in
theorem node (hj : 0 < j.val) (hb : Expr U b) (hr : ∀ᶠ z in U.line, conj (b z) = b z) :
    ∃ N : Node (S.field hb hr), Reduced N.n j ∧ N.d = ones m := by
  have hl := S.reduced D hj
  refine ⟨⟨S.target D,ones m,S.position,hl.toLeading.nonzero,by simp,S.num_limit D,S.den_limit D,?_⟩,hl,rfl⟩
  refine S.state_limit.congr' (.of_forall fun z => ?_)
  simp only [field,Coordinate.sample,Coordinate.transform_val,sub_zero]

end Field.Inner
end Hilbert16.Interior.Scene

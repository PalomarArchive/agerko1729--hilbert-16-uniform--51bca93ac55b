module

public import Hilbert16.Interior.LinkShrinkScale

@[expose] public section

/-! # Reading reciprocal clocks and finite slope germs -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Flags Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {q : (Fin n → ℝ) →L[ℝ] X} (v : X →L[ℝ] ℝ) (H : Bridge.Clock C (v ∘ q ∘ C.back))

theorem normalized : Tracked (fun w : Env C X => v (arg C q w)/C.scales H.r w.1) (H.a H.r) := by
  have hd := H.support _ H.pos.ne'
  let k (j) (w : Env C X) := H.a j*(C.scales j w.1/C.scales H.r w.1)
  have hs : Tracked (∑ j ∈ Finset.Iio H.r,k j) 0 := by
    refine Tracked.sum _ fun j hj => ?_
    by_cases he : H.a j = 0
    · simpa [k,he] using Tracked.const (C := C) (X := X) 0
    have h := (Tracked.const (H.a j)).mul (Tracked.smaller_scale (X := X) hd (H.support _ he) (Finset.mem_Iio.mp hj))
    rw [mul_zero] at h
    exact h
  let a := fun w : Env C X => H.u w.1.2+H.c+v w.2
  have ha : Tracked a (H.u C.box.b+H.c) := by
    refine ⟨_,_,Layout.UniformAction.ordinary (analytic_extra H v _),?_,Eventually.of_forall fun w => ?_⟩
    · simp [extra,Complexify.extendMap_eq]
    change extra H v (eval C w.1 w.2).2 = _
    rw [point]
    simp only [a,extra,Complexify.extendMap_eq,Complex.ofReal_add]
  have h := (Tracked.const (H.a H.r)).add (hs.add (ha.mul (Tracked.inverse_scale hd)))
  rw [mul_zero,add_zero,add_zero] at h
  refine h.congr (Eventually.of_forall fun w => ?_)
  have hn : C.scales H.r w.1 ≠ 0 := by rw [C.scales_dep hd]; exact Real.exp_ne_zero _
  have he := H.equal w.1
  change v (q (C.back w.1)) = _ at he
  simp only [Pi.add_apply,Pi.mul_apply,Finset.sum_apply,arg,map_add,he,k,a]
  rw [add_div,add_div,add_div,mul_div_cancel_right₀ _ hn,Finset.sum_div]
  simp only [div_eq_mul_inv,mul_assoc]
  ring

include H in
theorem reciprocal : Step C q (fun x => (v x)⁻¹) := by
  have hd := H.support _ H.pos.ne'
  have ht := (Tracked.inverse_scale (X := X) hd).mul ((normalized v H).inv H.pos.ne')
  refine Tracked.step (ht.congr (Eventually.of_forall fun w => ?_))
  have hn : C.scales H.r w.1 ≠ 0 := by rw [C.scales_dep hd]; exact Real.exp_ne_zero _
  change (C.scales H.r w.1)⁻¹*(v (arg C q w)/C.scales H.r w.1)⁻¹ = (v (arg C q w))⁻¹
  rw [inv_div,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

variable (w : X →L[ℝ] ℝ) (K : Bridge.Clock C (w ∘ q ∘ C.back))

theorem fraction (he : K.r ≤ H.r) : Step C q (fun x => w x/v x) := by
  have hd := H.support _ H.pos.ne'
  have hk := K.support _ K.pos.ne'
  have hh (x : Env C X) : C.scales H.r x.1 ≠ 0 := by rw [C.scales_dep hd]; exact Real.exp_ne_zero _
  have ht (x : Env C X) : C.scales K.r x.1 ≠ 0 := by rw [C.scales_dep hk]; exact Real.exp_ne_zero _
  have ha : ∃ a, Tracked (fun x : Env C X => C.scales K.r x.1/C.scales H.r x.1) a := by
    rcases he.eq_or_lt with h|h
    · exact ⟨1,(Tracked.const 1).congr (Eventually.of_forall fun x => by dsimp only; rw [h,div_self (hh x)])⟩
    exact ⟨0,Tracked.smaller_scale hd hk h⟩
  obtain ⟨_,ha⟩ := ha
  have hz := ((normalized w K).mul ha).mul ((normalized v H).inv H.pos.ne')
  refine Tracked.step (hz.congr ?_)
  filter_upwards [(high C q v H).eventually_gt_atTop 0] with x hx
  change 0 < v (arg C q x) at hx
  simp only [comp_apply,Pi.mul_apply,Pi.inv_apply]
  field_simp [hh x,ht x]

end Hilbert16.Interior.Links

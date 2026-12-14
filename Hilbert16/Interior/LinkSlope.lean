module

public import Hilbert16.Interior.LinkComparableClock

@[expose] public section

/-! # Limits of relative clock speeds on a displaced flag -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Interior.Links
open Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {f g : C.box.Scalar}
    (H : Bridge.Clock C f) (K : Bridge.Clock C g)

theorem relative_eq (he : K.r = H.r) : Tendsto (g/f) C.box.ranges (𝓝 (slope H K)) := by
  have ha := Bridge.clock_ratio C K.a K.r K.u K.c K.equal
  have hb := Bridge.clock_ratio C H.a H.r H.u H.c H.equal
  refine (ha.div hb H.pos.ne').congr' ?_
  filter_upwards [(C.scales_grow C.box.b H.r).eventually_gt_atTop 0,H.grows.eventually_gt_atTop 0] with w h₁ h₂
  change (g w/C.scales K.r w)/(f w/C.scales H.r w) = g w/f w
  rw [he]
  field_simp

theorem relative_lt (he : K.r < H.r) : Tendsto (g/f) C.box.ranges (𝓝 0) := by
  have ha := Bridge.clock_ratio C K.a K.r K.u K.c K.equal
  have hb := Bridge.clock_ratio C H.a H.r H.u H.c H.equal
  have hc := (C.scales_ordered C.box.b he).tendsto_div_nhds_zero
  have ht := (ha.div hb H.pos.ne').mul hc
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [(C.scales_grow C.box.b H.r).eventually_gt_atTop 0,
    (C.scales_grow C.box.b K.r).eventually_gt_atTop 0,H.grows.eventually_gt_atTop 0] with w h₁ h₂ h₃
  change (g w/C.scales K.r w)/(f w/C.scales H.r w)*(C.scales K.r w/C.scales H.r w) = g w/f w
  field_simp

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (q : (Fin n → ℝ) →L[ℝ] X) (v w : X →L[ℝ] ℝ) (T : Bridge.Clock C (v ∘ q ∘ C.back))

include T in
theorem relative_near {s : ℝ} (ht : Tendsto ((w ∘ q ∘ C.back)/(v ∘ q ∘ C.back)) C.box.ranges (𝓝 s)) :
    Tendsto (fun x => w (arg C q x)/v (arg C q x)) (near C X) (𝓝 s) := by
  let y := fun x => q (C.back x)
  have hp : ∀ᶠ x in C.box.ranges, v (y x) ≠ 0 := (T.grows.eventually_gt_atTop 0).mono fun _ h => h.ne'
  have hc (x) : ContinuousAt y x := q.continuous.continuousAt.comp (C.analytic_back x).continuousAt
  have hv : Tendsto (fun x => w (y x)/v (y x)) C.box.nearby (𝓝 s) := by
    refine tendsto_def.mpr fun u hu => eventually_bind.mpr ?_
    filter_upwards [ht.eventually (eventually_eventually_nhds.mpr hu),hp] with x hx hp
    exact ((w.continuous.continuousAt.comp (hc x)).div (v.continuous.continuousAt.comp (hc x)) hp).eventually hx
  have h₀ : ∀ᶠ x in C.box.nearby, v (y x) ≠ 0 := by
    refine eventually_bind.mpr ?_
    exact hp.mono fun x h => (v.continuous.continuousAt.comp (hc x)).eventually_ne h
  have hh (a : X →L[ℝ] ℝ) : Tendsto (fun x : Env C X => a x.2 / v (arg C q x)) (near C X) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,comp_apply] using
      ((a.continuous.tendsto 0).comp tendsto_snd).mul (tendsto_inv_atTop_zero.comp (high C q v T))
  have h := ((hv.comp tendsto_fst).mul ((hh v).const_sub 1)).add (hh w)
  rw [sub_zero,mul_one,add_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_fst.eventually h₀,(high C q v T).eventually_gt_atTop 0] with x h₀ hx
  change w (y x.1) / v (y x.1)*(1-v x.2/v (arg C q x)) + w x.2/v (arg C q x) = _
  change 0 < v (arg C q x) at hx
  field_simp
  simp only [arg,map_add,y]
  ring

end Hilbert16.Interior.Links

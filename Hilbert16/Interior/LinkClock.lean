module

public import Hilbert16.Interior.LinkAffine

@[expose] public section

/-! # The leading positive scale of an unbounded affine clock -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Flags
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)

structure Clock (f : C.box.Scalar) where
  a : Fin (C.n+1) → ℝ
  support : ∀ i, a i ≠ 0 → C.layout.dep i
  r : Fin (C.n+1)
  pos : 0 < a r
  u : C.box.Y →L[ℝ] ℝ
  c : ℝ
  equal : ∀ w, f w = a r*C.scales r w + ((∑ i ∈ Finset.Iio r, a i*C.scales i w)+(u w.2+c))

theorem clock_ratio (a : Fin (C.n+1) → ℝ) (r : Fin (C.n+1))
    (u : C.box.Y →L[ℝ] ℝ) (c : ℝ) {f : C.box.Scalar}
    (he : ∀ w, f w = a r*C.scales r w + ((∑ i ∈ Finset.Iio r, a i*C.scales i w)+(u w.2+c))) :
    Tendsto (fun w => f w/C.scales r w) C.box.ranges (𝓝 (a r)) := by
  have hh := C.scales_grow C.box.b r
  have hj : Tendsto (fun w => (u w.2+c)*(C.scales r w)⁻¹) C.box.ranges (𝓝 0) := by
    simpa only [mul_zero,Elimination.Box.ranges,Function.comp_apply] using (((u.continuous.tendsto C.box.b).comp tendsto_snd).add_const c).mul
      (tendsto_inv_atTop_zero.comp hh)
  have hi (i) (h : i ∈ Finset.Iio r) :
      Tendsto (fun w => a i * (C.scales i w / C.scales r w)) C.box.ranges (𝓝 0) := by
    simpa only [mul_zero,Elimination.Box.ranges,Function.comp_apply] using ((C.scales_ordered C.box.b (Finset.mem_Iio.mp h)).tendsto_div_nhds_zero.const_mul (a i))
  have ht := ((tendsto_finsetSum _ hi).add hj).const_add (a r)
  simp only [Finset.sum_const_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hh.eventually_gt_atTop 0] with w hw
  change _ = f w / C.scales r w
  rw [he,add_div,add_div,mul_div_cancel_right₀ _ hw.ne',Finset.sum_div]
  simp only [div_eq_mul_inv,mul_assoc]

variable {C} {f : C.box.Scalar} (H : Clock C f)

include H in
theorem Clock.grows : Tendsto f C.box.ranges atTop := by
  have ht := (clock_ratio C H.a H.r H.u H.c H.equal).eventually_const_lt (half_lt_self H.pos)
  have hr := C.scales_grow C.box.b H.r
  refine tendsto_atTop_mono' C.box.ranges ?_ (hr.const_mul_atTop (half_pos H.pos))
  filter_upwards [ht,hr.eventually_gt_atTop 0] with w hw hs
  exact ((lt_div_iff₀ hs).mp hw).le

variable (C)

theorem linear_clock (q : (Fin n → ℝ) →L[ℝ] ℝ) (hp : ∀ᶠ i in atTop, 0 ≤ q (z (C.σ i))) :
    (∃ (u : C.box.Y →L[ℝ] ℝ) (c : ℝ), ∀ w, q (C.back w) = u w.2+c) ∨ Nonempty (Clock C (q ∘ C.back)) := by
  classical
  obtain ⟨A⟩ := affine_linear C q
  let S := Finset.univ.filter (fun i => A.a i ≠ 0)
  by_cases hs : S.Nonempty
  swap
  · have he (i) : A.a i = 0 := by by_contra h; exact hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩
    exact .inl ⟨A.u,A.c,fun w => by simpa [he] using A.equal w⟩
  let r := S.max' hs
  have hn : A.a r ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have he (w) : (q ∘ C.back) w = A.a r*C.scales r w + ((∑ i ∈ Finset.Iio r,A.a i*C.scales i w)+(A.u w.2+A.c)) := by
    have ht : ∑ i ∈ insert r (Finset.Iio r), A.a i*C.scales i w = ∑ i, A.a i*C.scales i w := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have h : A.a i = 0 := by
        by_contra h
        have hv : i ≤ r := S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
        exact hi (Finset.mem_insert.mpr (hv.eq_or_lt.imp_right Finset.mem_Iio.mpr))
      simp [h]
    rw [A.equal,← ht,Finset.sum_insert (by simp),add_assoc]
  have hh := (clock_ratio C A.a r A.u A.c he).comp C.box.hits
  have hr := ((C.scales_grow C.box.b r).comp C.box.hits).eventually_ge_atTop 0
  have hpos : 0 ≤ A.a r := ge_of_tendsto hh (by
    filter_upwards [C.domain,hp,hr] with i hi hp hr
    change 0 ≤ q (C.back (C.coords (z (C.σ i)))) / _
    rw [C.back_coords hi]
    exact div_nonneg hp hr)
  exact .inr ⟨⟨A.a,A.support,r,lt_of_le_of_ne hpos hn.symm,A.u,A.c,he⟩⟩

end Hilbert16.Interior.Bridge

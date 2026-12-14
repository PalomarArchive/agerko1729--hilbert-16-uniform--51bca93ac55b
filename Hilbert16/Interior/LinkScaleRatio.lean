module

public import Hilbert16.Interior.LinkScaleId

@[expose] public section

/-! # Recovering a missing quotient coordinate from an approximate ratio argument -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Flags Elimination

theorem product_limit {α : Type} {l : Filter α} {v w a : α → ℝ}
    (hv : Tendsto v l atTop) (h : ∀ᶠ x in l, |a x*w x-v x| ≤ 1) :
    Tendsto (a*w/v) l (𝓝 1) := by
  have hh : Tendsto (fun x => (a x*w x-v x)/v x) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero.comp hv)
    filter_upwards [h,hv.eventually_gt_atTop 0] with x h hv
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hv]
    exact (div_le_div_of_nonneg_right h hv.le).trans_eq (one_div _)
  have ht := hh.add_const 1
  rw [zero_add] at ht
  refine ht.congr' ((hv.eventually_gt_atTop 0).mono fun x hx => ?_)
  change (a x*w x-v x)/v x+1 = a x*w x/v x
  field_simp
  ring

variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {v w b : (Fin n → ℝ) → ℝ}
  (L : Bridge.Clock C (v ∘ C.back)) (W : Bridge.Clock C (w ∘ C.back))

abbrev samples (C : Flagged z) := Filter.map (z ∘ C.σ) atTop

theorem sample_limit {α : Type} {l : Filter α} {g : (Fin n → ℝ) → α}
    (h : Tendsto (g ∘ C.back) C.box.ranges l) : Tendsto g (samples C) l := by
  refine tendsto_map'_iff.mpr ((h.comp C.box.hits).congr' ?_)
  filter_upwards [C.domain] with i hi
  exact congrArg g (C.back_coords hi)

theorem sample_ratio : Tendsto (v / C.layout.scale L.r) (samples C) (𝓝 (L.a L.r)) :=
  sample_limit (Bridge.clock_ratio C L.a L.r L.u L.c L.equal)

def Split (C : Flagged z) (r s : Fin (C.n+1)) :=
  ∃ t < r, C.layout.dep t ∧ C.layout.coeff r - C.layout.coeff s = C.layout.coeff t

theorem ratio_split (B : Bridge.Clock C (b ∘ C.back)) (hh : Tendsto (b*w/v) (samples C) (𝓝 1)) :
    Split C L.r W.r := by
  let c := (1*L.a L.r)/(W.a W.r*B.a B.r)
  have hc : 0 < c := div_pos (mul_pos zero_lt_one L.pos) (mul_pos W.pos B.pos)
  have h₁ := C.layout.grows L.r
  have h₂ := C.layout.grows W.r
  have h₃ := C.layout.grows B.r
  have h : Tendsto (C.layout.scale W.r*C.layout.scale B.r/C.layout.scale L.r) (samples C) (𝓝 c) := by
    refine ((hh.mul (sample_ratio L)).div ((sample_ratio W).mul (sample_ratio B)) (mul_pos W.pos B.pos).ne').congr' ?_
    filter_upwards [(sample_limit L.grows).eventually_gt_atTop 0,(sample_limit W.grows).eventually_gt_atTop 0,
      (sample_limit B.grows).eventually_gt_atTop 0,h₁.eventually_gt_atTop 0,h₂.eventually_gt_atTop 0,h₃.eventually_gt_atTop 0]
      with x hL hW hB h₁ h₂ h₃
    simp only [Pi.mul_apply,Pi.div_apply]
    field_simp
  have hb : B.r < L.r := by
    by_contra! he
    have hdiv : Tendsto (C.layout.scale W.r*C.layout.scale B.r/C.layout.scale L.r) (samples C) atTop := by
      refine tendsto_atTop_mono' _ ?_ h₂
      filter_upwards [h₁.eventually_gt_atTop 0,h₂.eventually_ge_atTop 0,C.layout.ordered he] with x h₁ h₂ h₃
      exact (le_div_iff₀ h₁).mpr (mul_le_mul_of_nonneg_left h₃ h₂)
    exact not_tendsto_nhds_of_tendsto_atTop hdiv _ h
  have hj := B.support _ B.pos.ne'
  exact ⟨B.r,hb,hj,C.layout.coeff_mul (L.support _ L.pos.ne') (W.support _ W.pos.ne') hj hc h⟩

def Proxy (C : Flagged z) (v w : (Fin n → ℝ) → ℝ) :=
  ∃ b : (Fin n → ℝ) →L[ℝ] ℝ, ∀ᶠ x in samples C, 0 ≤ b x ∧ |b x*w x-v x| ≤ 1

theorem Proxy.split (h : Proxy C v w) (hr : W.r < L.r) : Split C L.r W.r := by
  obtain ⟨b,hb⟩ := h
  have hp := product_limit (sample_limit L.grows) (hb.mono fun _ h => h.2)
  rcases Bridge.linear_clock C b (hb.mono fun _ h => h.1) with ⟨a,c,hc⟩|H
  · have ha : Tendsto b (samples C) (𝓝 (a C.box.b+c)) :=
      sample_limit ((((a.continuous.tendsto _).comp tendsto_snd).add_const c).congr' (.of_forall fun x => (hc x).symm))
    have ht : Tendsto (w/v) (samples C) (𝓝 0) := sample_limit (relative_lt L W hr)
    have hz : Tendsto (⇑b*w/v) (samples C) (𝓝 0) := by
      have hh := ha.mul ht
      rw [mul_zero] at hh
      exact hh.congr' (.of_forall fun x => (mul_div_assoc _ _ _).symm)
    exact (one_ne_zero (tendsto_nhds_unique hp hz)).elim
  exact ratio_split L W H.some hp

end Hilbert16.Interior.Links


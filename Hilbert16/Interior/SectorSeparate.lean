module

public import Hilbert16.Interior.SectorLower
public import Hilbert16.Interior.ContourMatch
public import Hilbert16.Interior.SectorStable

@[expose] public section

/-! # Separation persists under small independent shifts of the real arguments -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Elimination
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n N : ℕ} {z : ℕ → Fin N → ℝ} {C : Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n} {p : Q} {b e r a : ℝ}
variable (T : Bridge.Clock C (L ∘ q ∘ C.back))

lemma ordered_gap (S : Bridge.Clock C (lower ∘ q ∘ C.back)) (hs : S.r < T.r) :
    Tendsto (fun x => L (q (C.back x))-lower (q (C.back x))) C.box.ranges atTop := by
  have hj := (Bridge.clock_ratio C T.a T.r T.u T.c T.equal).sub
    ((Bridge.clock_ratio C S.a S.r S.u S.c S.equal).mul (C.scales_ordered C.box.b hs).tendsto_div_nhds_zero)
  rw [mul_zero,sub_zero] at hj
  have hu := C.scales_grow C.box.b T.r
  refine tendsto_atTop_mono' _ ?_ (hu.const_mul_atTop (half_pos T.pos))
  filter_upwards [hj.eventually_const_le (half_lt_self T.pos),hu.eventually_gt_atTop 0,
    (C.scales_grow C.box.b S.r).eventually_gt_atTop 0] with w hw hv he
  rw [div_mul_div_cancel₀ he.ne',← sub_div,le_div_iff₀ hv] at hw
  exact hw

lemma ordered_near (S : Bridge.Clock C (lower ∘ q ∘ C.back)) (hs : S.r < T.r) :
    ∀ᶠ w in near C (Point Q n),lower (arg C q w) < L (arg C q w) := by
  let v : Point Q n →L[ℝ] ℝ := L-lower
  have h : ∀ᶠ w in C.box.nearby,1 < v (q (C.back w)) := by
    refine eventually_bind.mpr ?_
    filter_upwards [(ordered_gap T S hs).eventually_gt_atTop 1] with w hw
    have hc := v.continuous.continuousAt.comp (q.continuous.continuousAt.comp (C.analytic_back w).continuousAt)
    exact hc.eventually (Ioi_mem_nhds hw)
  have he : ∀ᶠ t in 𝓝 (0:Point Q n), -1 < v t := (v.continuous.tendsto 0).eventually_const_lt (by simp)
  filter_upwards [tendsto_fst.eventually h,tendsto_snd.eventually he] with u hu ht
  apply sub_pos.mp
  change 0 < v (arg C q u)
  rw [arg,map_add]; linarith

lemma pivot_small (A : ℝ) : ∀ᶠ t : ℝ in atTop, 500 < Real.log t ∧ 100*(A*Real.log t)<t := by
  have H := Real.tendsto_log_atTop
  filter_upwards [H.eventually_gt_atTop 500,H.eventually (Defects.poly_exp (100*A+1) 1 one_pos),
    eventually_gt_atTop (0:ℝ)] with t ht hh hv
  rw [one_mul,Real.exp_log hv,pow_one] at hh
  exact ⟨ht,by linarith⟩

lemma real_allowed {x : Point Q n} {A : ℝ} (hA : 0 < A) (hq : 1 < lower x) (hL : lower x < L x)
    (hh : 500 < Real.log (L x) ∧ 100*(A*Real.log (L x))<L x) (hδ : |x.1.2.2.2.2| < Contour.width) :
    Contour.Admissible true A (Contour.realSite x.1.2.2) := by
  have h := zero_lt_one.trans hq
  have he := h.trans hL
  let v := Contour.realSite x.1.2.2
  have h₁ : ‖Contour.q v‖ = lower x := by change ‖(lower x:ℂ)‖ = _; simp [abs_of_pos h]
  have h₂ : ‖Contour.L v‖ = L x := by change ‖(L x:ℂ)‖ = _; simp [abs_of_pos he]
  change Contour.Admissible true A v
  refine ⟨hA,h,?_,?_,by rwa [h₁],by rwa [h₁,h₂],by rw [h₂]; exact hh.1,?_,?_⟩
  · change -lower x/250<0; linarith
  · change -L x/250<0; linarith
  · rw [Contour.pivot_re,h₂]; exact hh.2
  change ‖(x.1.2.2.2.2:ℂ)‖ < _
  simpa using hδ

theorem separation (h : Hits C q p b e) (hb : 0 < b) (ht : Ahead T) :
    ∀ᶠ w in near C (Point Q n),lower (arg C q w) < L (arg C q w) := by
  rcases ht.2.2 with hl|⟨S,hS,_⟩
  · obtain ⟨W,_⟩ := lower_key h hb hl
    filter_upwards [W.limit.eventually_lt_const (lt_add_one W.value),
      (high C q L T).eventually_gt_atTop (W.value+1)] with w hw hu
    exact hw.trans hu
  exact ordered_near T S hS

end Hilbert16.Interior.Links.Action

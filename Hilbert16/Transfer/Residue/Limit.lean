module

public import Hilbert16.Transfer.Residue.Origin

@[expose] public section

/-! Convergence of the two-scale transfer to its analytic
ordinary coefficient, including on real clocks. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}

def zeroth (y : Y) := F.pole (0,0) (0,y)
namespace Small
variable {F} {R : Grid} (h : F.Small R) {T : ℝ}
include h

lemma center_spread (w : List I) : Spread F.A 0 (L.costs w) := by
  intro b k hk
  obtain ⟨a,ha,he⟩ := h.fast.spread w b k hk
  change 2*F.A*k.length ≤ (value a 0).re at he
  exact ⟨a,ha,by linarith [(le_abs_self _).trans (Complex.abs_re_le_norm (value a 0)),norm_nonneg (value a 0)]⟩

omit h in
lemma center_term (w : List I) (hs : Spread F.A c (L.costs w)) (hy : y ∈ J) :
    AnalyticAt ℂ (F.poleTerm (0,0) w) (c,y) ∧ ‖F.poleTerm (0,0) w (c,y)‖ ≤ F.B.weightOf w := by
  obtain ⟨ha,he⟩ := hs.project F.B.pos
  refine ⟨((F.amp_hol hy w).comp_of_eq (x := (c,y)) analyticAt_snd rfl).mul (ha.comp_of_eq analyticAt_fst rfl),?_⟩
  have ht := F.scale (free F.B.pos) hy w zero_le_one (he.trans_eq (one_mul _).symm)
  simpa [poleTerm] using ht

theorem zeroth_hol : AnalyticOnNhd ℂ F.zeroth J := by
  refine AnalyticSeries.on_open F.openJ F.B.summable ?_ ?_
  · exact fun w _ hy => (center_term w (h.center_spread w) hy).1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  exact fun w _ hy => (center_term w (h.center_spread w) hy).2

theorem near (hz : R.Zone F.A T c z) (hy : y ∈ J) :
    ‖F.endpt ((c,z),y)-F.pole (0,0) (c,y)‖ ≤ (∑' w,F.B.weightOf w)*Real.exp (-R.ω*(c*z).re/2) := by
  have ht := hz.cone F.B.pos h.rates h.fast
  have he := (F.B.summable.of_norm_bounded fun w => F.cone_term hy w (ht w)).hasSum
  rw [← F.eq_sum ((c,z),y)] at he
  have hp := (F.B.summable.of_norm_bounded fun w => (center_term w (ht w).spread hy).2).hasSum
  let C := Real.exp (-(R.ω*(c*z).re)/2)
  have hu (w : List I) : ‖F.amp w y*kernel (L.costs w) (c,z)-F.poleTerm (0,0) w (c,y)‖ ≤ C*F.B.weightOf w := by
    have hv := origin_estimate (ht w) (fun b hb => hz.next (h.rates.costs w _ hb))
    have ha := F.scale (free F.B.pos) hy w (Real.exp_pos _).le hv
    simpa only [poleTerm,mul_sub,free_constant,mul_one] using ha
  have ha := (he.sub hp).norm_le_of_bounded (F.B.summable.hasSum.mul_left C) hu
  exact ha.trans_eq (by rw [neg_mul,mul_comm C])

theorem limit {X : Type*} {l : Filter X} {C Z : X → ℂ} {u : X → Y} (hy : y ∈ J)
    (ho : Tendsto u l (𝓝 y)) (hc : Tendsto C l (𝓝 0)) (hw : Tendsto (fun x => (C x*Z x).re) l atTop)
    (hz : ∀ᶠ x in l, ∃ T, R.Zone F.A T (C x) (Z x)) :
    Tendsto (fun x => F.endpt ((C x,Z x),u x)) l (𝓝 (F.zeroth y)) := by
  have hu := ho.eventually (F.openJ.mem_nhds hy)
  have hs : Tendsto (fun x => F.pole (0,0) (C x,u x)) l (𝓝 (F.zeroth y)) := by
    refine tendsto_tsum_of_dominated_convergence F.B.summable ?_ ?_
    · exact fun w => (center_term w (h.center_spread w) hy).1.continuousAt.tendsto.comp (hc.prodMk_nhds ho)
    filter_upwards [hu,hz] with x hx he w
    exact (center_term w (he.choose_spec.1.spread h.rates h.fast w) hx).2
  have hd : Tendsto (fun x => F.endpt ((C x,Z x),u x)-F.pole (0,0) (C x,u x)) l (𝓝 0) := by
    have hv := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hw.const_mul_atTop (half_pos R.pos)))).const_mul (∑' w,F.B.weightOf w)
    rw [mul_zero] at hv
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [hu,hz] with x hx he
    exact (h.near he.choose_spec hx).trans_eq (by dsimp; congr 2; ring)
  simpa only [sub_add_cancel,zero_add] using hd.add hs

end Small
end Family
end Hilbert16.Transfer.Cluster


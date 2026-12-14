module

public import Hilbert16.Transfer.Residue.First
public import Hilbert16.Transfer.Residue.Limit

@[expose] public section

/-! Concentration of the zero fast prefix. -/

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
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h

variable {X : Type*} {l' : Filter X} {C Z : X → ℂ} {u : X → Y}
  (hy : y ∈ J) (ho : Tendsto u l' (𝓝 y)) (hc : Tendsto C l' (𝓝 0))
include hy ho hc

lemma origin_limit (hz : ∀ᶠ x in l', R.Good (C x)) :
    Tendsto (fun x => F.pole (0,0) (C x,u x)) l' (𝓝 (F.zeroth y)) := by
  refine tendsto_tsum_of_dominated_convergence F.B.summable ?_ ?_
  · exact fun w => (center_term w (h.center_spread w) hy).1.continuousAt.tendsto.comp (hc.prodMk_nhds ho)
  filter_upwards [ho.eventually (F.openJ.mem_nhds hy),hz] with x hx he w
  exact (center_term w (he.spread h.rates h.fast w) hx).2

theorem leading_limit (hw : Tendsto (fun x => (Z x).re) l' atTop)
    (hz : ∀ᶠ x in l', ∃ δ : ℝ, h.Reserve n δ (C x) (Z x)) :
    Tendsto (fun x => h.packet 0 0 ((C x,h.damping (Z x)),u x)) l' (𝓝 (F.zeroth y)) := by
  have hs := h.origin_limit hy ho hc (hz.mono fun _ he => he.choose_spec.good)
  have hd : Tendsto (fun x => h.packet 0 0 ((C x,h.damping (Z x)),u x)-F.pole (0,0) (C x,u x)) l' (𝓝 0) := by
    have hv := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hw.const_mul_atTop (half_pos R.pos)))).const_mul (2*(∑' w,F.B.weightOf w))
    rw [mul_zero] at hv
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [ho.eventually (F.openJ.mem_nhds hy),hz] with x hx he
    exact (he.choose_spec.front hx).trans_eq (by dsimp; congr 2; ring)
  simpa only [sub_add_cancel,zero_add] using hd.add hs

end Small
end Family
end Hilbert16.Transfer.Cluster

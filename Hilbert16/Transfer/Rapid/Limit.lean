module

public import Hilbert16.Transfer.Rapid.Near

@[expose] public section

/-! Uniform concentration in the rapidly damped equation. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {F : Family L J} {y : Y} {C d A T : ℝ} {w : List I}
namespace Scheme
variable (P : Scheme F ω)
include P

@[simp] lemma entry_zero (i : ℕ) (x : Args Y) : P.entry i 0 x = P.piece i 0 0 (x.1,x.2.2) := by
  simp [entry,blend,degrees]

variable {X : Type*} {f : Filter X} {g Z : X → ℂ} {ord : X → Y} (hy : y ∈ J)
    (ho : Tendsto ord f (𝓝 y)) (hg : Tendsto g f (𝓝 0)) (hw : Tendsto (fun x => (Z x).re) f atTop)
include hy ho hg hw

theorem limit (hc : ∀ᶠ x in f, 4 < ((g x)⁻¹).re ∨ 4 < |((g x)⁻¹).im|)
    (hq : Tendsto (fun x => ((g x)⁻¹*Z x).re) f atTop)
    (hz : ∀ᶠ x in f, ∃ T, Zone F.A T (g x)⁻¹ (Z x)) :
    Tendsto (fun x => F.endpt (((g x)⁻¹,Z x),ord x)) f (𝓝 (P.origin y)) := by
  have hs := P.piece_limit hy ho hg (hc.mono fun _ h => h.imp LT.lt.le LT.lt.le)
  simp only [piece,Nat.factorial_zero,Nat.cast_one,div_one] at hs
  have hm : Tendsto (fun x => min (ω*(Z x).re) ((g x)⁻¹*Z x).re) f atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [(hw.const_mul_atTop P.pos).eventually_ge_atTop b,hq.eventually_ge_atTop b] with x hx hy
    exact le_min hx hy
  have hd : Tendsto (fun x => F.endpt (((g x)⁻¹,Z x),ord x)-F.pole (label ω 0 0,0) ((g x)⁻¹,ord x)) f (𝓝 0) := by
    have hh := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hm.atTop_div_const two_pos))).const_mul ((base ω 0/1)^span ω 0 0*∑' w,F.B.weightOf w)
    rw [mul_zero] at hh
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [hc,hz,ho.eventually (F.openJ.mem_nhds hy)] with x hc hz hy
    simpa only [errorBound,lead,neg_div,Function.comp_apply] using P.near hz.choose_spec hy hc
  simpa only [sub_add_cancel,zero_add] using hd.add hs

theorem packet_limit (hr : ∀ᶠ x in f, ∃ δ, P.Reserve δ 0 (g x)⁻¹ (Z x)) :
    Tendsto (fun x => P.packet 0 (g x,amps ω (Z x),ord x)) f (𝓝 (P.origin y)) := by
  have hs := P.piece_limit hy ho hg (hr.mono fun _ h => h.choose_spec.regular.strong.imp LT.lt.le LT.lt.le)
  have hd : Tendsto (fun x => P.packet 0 (g x,amps ω (Z x),ord x)-P.piece 0 0 0 (g x,ord x)) f (𝓝 0) := by
    have hh := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hw.const_mul_atTop (by linarith [P.pos] : 0 < 7*ω/16)))).const_mul (2*∑' w,F.B.weightOf w)
    rw [mul_zero] at hh
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [hr,ho.eventually (F.openJ.mem_nhds hy)] with x hx hy
    have ht := hx.choose_spec.tail hy le_rfl 1
    simp only [Finset.sum_range_one,entry_zero,phase,inv_inv,Nat.cast_one,one_mul] at ht
    exact ht.trans_eq (by dsimp; congr 2; ring)
  simpa only [sub_add_cancel,zero_add] using hd.add hs

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster


module

public import Hilbert16.Interior.Frame

@[expose] public section

/-! # Regular graph and exact transfer after clock normalization (§13.9) -/

namespace Hilbert16.Interior.Frame.Transfer

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

variable {P Q Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {D : Frame P} (R : D.Transfer Q) (S : Slots Q Z)

def Consistent (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ x y, Surface.Runs V U x y → D.args R.coeff (p,x,y) ∈ R.dom.U →
    ∀ q ∈ U, D.clock p (x,y) q ∈ Time →
      let a := (R.coeff (D.times (p,x,y)),D.clock p (x,y) q,D.state p q)
      D.length p (x,y) * fderiv ℝ (D.state p) q (V q) = R.F a * D.speed p V q ∧ AnalyticAt ℝ R.F a

variable {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}

theorem change (h : D.Regular p V U) (hc : R.Consistent p V U) (hr : Surface.Runs V U x y)
    (ha : D.args R.coeff (p,x,y) ∈ R.dom.U) :
    Nonempty (Change R.F (D.args R.coeff (p,x,y)) V U x y (D.state p y)) := by
  let L := D.length p (x,y)
  have hL : 0 < L := h.positive hr
  refine ⟨⟨D.clock p (x,y),D.state p,fun q => D.speed p V q/L,
    by simp [clock],div_self hL.ne',rfl,rfl,h.av,?_,?_,h.state.differentiableOn,
    fun q hq => (div_pos (h.inc q hq) hL).le,?_,?_⟩⟩
  · exact fun q hq => ((h.time q hq).sub analyticAt_const).div analyticAt_const hL.ne'
  · exact fun q hq => (h.speed q hq).div analyticAt_const hL.ne'
  · intro q hq
    have hd := (((h.time q hq).differentiableAt.hasFDerivAt.sub_const (D.time p x)).mul_const L⁻¹).fderiv
    change fderiv ℝ (fun w => (D.time p w-D.time p x)/L) q (V q) = _
    simp only [div_eq_mul_inv]
    rw [hd]
    simp [speed,mul_comm]
  intro q hq ht
  obtain ⟨he,hf⟩ := hc x y hr ha q hq ht
  refine ⟨?_,hf⟩
  change _ = R.F (R.coeff _,_,_) * (D.speed p V q / L)
  rw [← mul_div_assoc,eq_div_iff hL.ne',mul_comm]
  exact he

theorem transverse (h : D.Regular p V U) (hr : Surface.Runs V U x y) :
    ∃ v : Plane, fderiv ℝ ((R.graph S).arg p) (x,y) (0,v) = 0 ∧
      fderiv ℝ ((R.graph S).output p) (x,y) (0,v) ≠ 0 := by
  obtain ⟨v,ht,hz⟩ := h.transverse _ hr.stop
  let i := ContinuousLinearMap.fst ℝ Plane Plane
  let j := ContinuousLinearMap.snd ℝ Plane Plane
  have h₁ := (h.time x hr.start).differentiableAt.hasFDerivAt.comp (x,y) i.hasFDerivAt
  have h₂ := (h.time y hr.stop).differentiableAt.hasFDerivAt.comp (x,y) j.hasFDerivAt
  have z₁ := (h.state x hr.start).differentiableAt.hasFDerivAt.comp (x,y) i.hasFDerivAt
  have z₂ := (h.state y hr.stop).differentiableAt.hasFDerivAt.comp (x,y) j.hasFDerivAt
  have k := (hasFDerivAt_const (𝕜 := ℝ) p (x,y)).prodMk (h₁.prodMk h₂)
  have g := (R.analytic_coeff _ (h.base hr)).differentiableAt.hasFDerivAt.comp (x,y) k
  have he := (g.prodMk z₁).fderiv
  change fderiv ℝ (fun b => D.args R.coeff (p,b)) (x,y) = _ at he
  refine ⟨v,?_,?_⟩
  · rw [show (R.graph S).arg p = _ from funext (R.arg_eq S p),he]
    simp [i,j,ht,Prod.mk_zero_zero]
  change fderiv ℝ (D.state p ∘ j) (x,y) (0,v) ≠ 0
  rw [z₂.fderiv]
  exact hz

theorem physical [CompleteSpace Q] (h : D.Regular p V U)
    (hc : R.Consistent p V U) (hr : Surface.Runs V U x y)
    (ha : D.args R.coeff (p,x,y) ∈ R.dom.U) :
    Nonempty (Physical (R.graph S).rule p V (x,y) (S.put (D.args R.coeff (p,x,y)))) := by
  have hh : (R.graph S).admissible p (x,y) := ⟨h.base hr,by rwa [R.arg_eq]⟩
  obtain ⟨v,hv,ho⟩ := R.transverse S h hr
  apply (R.graph S).physical hh (0,v) hv ho h.open_U hr
  filter_upwards [(R.graph S).near_admissible hh] with e he hm
  have he' := he.2
  rw [R.arg_eq] at he' ⊢
  exact R.change h hc hm he'

end
end Hilbert16.Interior.Frame.Transfer

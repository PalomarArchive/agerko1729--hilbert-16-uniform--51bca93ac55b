module

public import Hilbert16.Reexpansion.TransverseInput

@[expose] public section

/-! The implicit sheet gives an honest change in the coarse rescaling. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.External.Coarse
open Elimination Box
variable {B D : Box} {A : B.Axis} {L : HitFloor} (V : Coarse A L D)

theorem continuous_param : Continuous V.param := continuous_fst.prodMk (continuous_fst.comp continuous_snd)

theorem cont : ∀ᶠ i in atTop, ContinuousAt V.point (V.box.atHit i) ∧ ContinuousAt V.scale (V.box.atHit i) := by
  filter_upwards [V.R.cont] with i hi
  have hd : ContinuousAt V.datum (V.box.atHit i) :=
    hi.comp (f := V.param) (x := V.box.atHit i) V.continuous_param.continuousAt
  have hs : ContinuousAt V.scale (V.box.atHit i) := hd.fst.snd
  exact ⟨((input_cont A.rest).continuousAt.comp hd).prodMk
    ((hs.pow V.j).mul continuousAt_snd.snd),hs⟩

theorem unique : ∀ᶠ i in atTop, ∀ᶠ q in 𝓝 (V.box.atHit i), V.map q = V.map (V.box.atHit i) → q = V.box.atHit i := by
  filter_upwards [V.anchor,V.hits,V.cont,V.R.unique,V.R.inc.tendsto_atTop.eventually L.pos] with i ha hh hc hu hp
  let y := V.box.atHit i
  filter_upwards [hc.1.eventually (V.C.box.openSet.eventually_mem ha.1),
    (V.continuous_param.tendsto y).eventually hu] with q hq hu he
  have hw : V.scale q = V.scale y := congrArg (width B) he
  have he' : V.point q = V.point y := V.C.injOn hq ha.1 (A.injective (congrArg (input B) he))
  have h₁ : input A.rest (V.datum q) = input A.rest (V.datum y) := congrArg Prod.fst he'
  have h₂ : V.datum q = V.datum y :=
    (both _ _).symm.trans ((congrArg₂ (pair A.rest) h₁ hw).trans (both _ _))
  have h₃ : V.param q = V.param y := hu h₂
  have h₄ : V.scale q ^ V.j * q.2.2 = V.scale y ^ V.j * y.2.2 := congrArg Prod.snd he'
  rw [hw,show V.scale y = _ from hh.2] at h₄
  obtain ⟨h₅,h₆⟩ := Prod.mk.inj h₃
  exact Prod.ext h₅ (Prod.ext h₆ (mul_left_cancel₀ (pow_ne_zero _ hp.ne') h₄))

def change : (external B L).Change V.box where
  σ := V.R.σ
  inc := V.R.inc
  dim := by
    change Module.finrank ℝ (D.Y × ℝ) ≤ B.dim
    rw [Module.finrank_prod,Module.finrank_self,← A.dim]
    exact Nat.add_le_add_right V.R.dim 1
  map := V.map
  hit := V.anchor.mono fun _ hi => hi.2
  cont := by
    filter_upwards [V.cont,V.anchor] with i hi ha
    have he := (A.analytic _).continuousAt.comp ((V.C.analytic _ ha.1).continuousAt.comp hi.1)
    exact (he.fst.prodMk hi.2).prodMk he.snd
  unique := V.unique
  fixed := V.lower.eventually V.R.fixed
  ordinary := by
    have h₁ := V.C.limit.comp V.point_limit
    have h₂ := A.put_limit.comp (V.param_limit.prodMk h₁)
    have h₃ := tendsto_snd.comp h₂
    exact h₃

theorem fits_simple {F : B.Scalar} (hf : V.K = A.field F) : Fitted V.change F V.j := by
  refine V.height_ratio.congr' ?_
  filter_upwards [V.point_limit.eventually V.C.large] with t ht
  have he : V.K (V.C.restore (V.point (V.box.slice t))) = (V.point (V.box.slice t)).2 :=
    V.C.apply_restore ht
  rw [← he]
  exact congrArg (fun K => K (V.C.restore (V.point (V.box.slice t))) / V.floor.r t^V.j) hf

end Hilbert16.Reexpansion.External.Coarse

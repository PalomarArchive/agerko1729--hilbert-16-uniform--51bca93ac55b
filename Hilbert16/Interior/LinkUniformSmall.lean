module

public import Hilbert16.Interior.LinkStrongSmall
public import Hilbert16.Interior.LinkUniformView

@[expose] public section

/-! # Rebuilding a saturation window after a faithful flag enlargement -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout.SmallSlope
open Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {r t : Fin (n+1)} {y : Y}
  {V : L.View bg J r} {I : Type} {M : Cluster.Letters I} {F : Cluster.Family M J} (P : SmallSlope V F)

theorem jets [l.NeBot] {B e : ℝ} (hj : J ∈ 𝓝 y) (ht : P.Saturated t) (hb : P.Window t B) (he : F.Reach e) :
    L.JetDisplaced bg y P.value F.zeroth := by
  have hs : P.vary.Saturated t := ⟨ht.lt,ht.dep,ht.split⟩
  have hw : P.vary.Window t B := ⟨hb.1,fun _ h => hb.2 _ h.1⟩
  have hr : (shiftCluster (n := n) F).Reach e := ⟨he.pos,fun _ h => he.fits _ h.2⟩
  obtain ⟨D,hd,hc,hg,hsd,hf⟩ := hs.frozen_family hw hr
  obtain ⟨a,ha⟩ := eventually_atTop.mp P.vary.safeBook
  exact ⟨D,⟨_,shiftDomain_mem hj,hg.development hsd,hg.clean,0,a,(hf a ha).since 0⟩,EventuallyEq.of_eq (hd.trans P.vary_value),EventuallyEq.of_eq hc⟩

theorem uniform {e : ℝ} (hj : J ∈ 𝓝 y) (ht : P.Saturated t) (he : F.Reach e) :
    L.UniformAction y P.value F.zeroth := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  let d := liftBG c Y
  have h₀ (i) (hi : H.dep i) : AnalyticAt ℂ (d i) (x,y) := (hc i hi).comp_of_eq analyticAt_fst rfl
  let u (w : X × Y) := 2*(P.σ/P.ρ)*Real.exp
    (cleanBG H d (R.index P.s) w + cleanBG H d (R.index t) w - cleanBG H d (R.index r) w).re
  have ha : ContinuousAt u (x,y) :=
    continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (Complex.continuous_re.continuousAt.comp
        (((analytic_clean h₀ _).add (analytic_clean h₀ _)).sub (analytic_clean h₀ _)).continuousAt))
  let B := |u (x,y)|+1
  have hb : u (x,y) < B := (le_abs_self _).trans_lt (lt_add_one _)
  obtain ⟨K,hK,ho,hk,W⟩ := window_view R V.dep h₀
    (((continuous_snd.tendsto (x,y)).eventually hj).and (ha.tendsto.eventually_le_const hb))
  have hp : AnalyticOnNhd ℂ (Prod.snd : X × Y → Y) K := fun _ _ => analyticAt_snd
  have hv : MapsTo Prod.snd K J := fun _ h => (hk h).1
  let D := F.reindex ho hp hv
  let Q : SmallSlope W D :=
    ⟨R.index P.s,R.inc P.lt,R.dep _ P.dep,P.D.embed R hp hv le_rfl,P.E.embed R hp hv P.lt.le,
      P.ρ,P.σ,P.rate,P.slow,P.R,P.admits.rates,P.admits.fast⟩
  have hs : Q.Saturated (R.index t) := ⟨R.inc ht.lt,R.dep _ ht.dep,hR.ratio V.dep P.dep ht.dep ht.split⟩
  have hw : Q.Window (R.index t) B := ⟨by dsimp [B]; positivity,fun _ h => (hk h).2⟩
  have hf : D.Reach e := ⟨he.pos,fun _ h => he.fits _ (hv h)⟩
  have hv' : Q.value = P.value ∘ R.project Prod.snd := by
    funext w
    change F.endpt (((P.E.embed (W:=W) R hp hv P.lt.le).high (R.index P.s) P.σ w /
      (P.D.embed (W:=W) R hp hv le_rfl).high (R.index r) P.ρ w,
      (P.D.embed (W:=W) R hp hv le_rfl).high (R.index r) P.ρ w),w.2.2) = _
    rw [P.D.embed_high (W:=W) R hp hv le_rfl,P.E.embed_high (W:=W) R hp hv P.lt.le]
    rfl
  have h := Q.jets hK hs hw hf
  rw [hv'] at h
  exact h.change (.of_forall fun y i hi => congrFun (cleanBG_dep i hi) y)

end Hilbert16.Flags.Layout.SmallSlope

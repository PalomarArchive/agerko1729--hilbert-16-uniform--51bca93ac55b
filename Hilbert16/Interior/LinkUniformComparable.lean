module

public import Hilbert16.Interior.LinkUniformView
public import Hilbert16.Flags.Freezing.Comparable

@[expose] public section

/-! # Comparable clocks under enlargement of the flag -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout.Comparable
open Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {r : Fin (n+1)} {y : Y}
  {V : L.View bg J r} {I : Type} {M : Cluster.Letters I} {F : Cluster.Family M J} (P : Comparable V F)

theorem jets [l.NeBot] (hj : J ∈ 𝓝 y) : L.JetDisplaced bg y P.value P.base := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp P.shift.safe
  obtain ⟨D,hd,hc,hg,hs,hf⟩ := P.shift.freezing_family (shiftDomain_open F.openJ) hM
  exact ⟨D,⟨_,shiftDomain_mem hj,hg.development hs,hg.clean,0,M,hf.since 0⟩,
    EventuallyEq.of_eq (hd.trans P.shift_value),EventuallyEq.of_eq hc⟩

theorem uniform (hj : J ∈ 𝓝 y) : L.UniformAction y P.value P.base := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  let d := liftBG c Y
  have h₀ (i) (hi : H.dep i) : AnalyticAt ℂ (d i) (x,y) := (hc i hi).comp_of_eq analyticAt_fst rfl
  obtain ⟨K,hK,ho,hk,W⟩ := window_view R V.dep h₀ ((continuous_snd.tendsto (x,y)).eventually hj)
  have hp : AnalyticOnNhd ℂ (Prod.snd : X × Y → Y) K := fun _ _ => analyticAt_snd
  let D := F.reindex ho hp hk
  let Q : Comparable W D :=
    ⟨P.D.embed R hp hk le_rfl,P.E.embed R hp hk le_rfl,P.ρ,P.rate,P.R,P.admits.letters,P.admits.positive⟩
  have hv : Q.value = P.value ∘ R.project Prod.snd := by
    funext w
    change F.endpt (((P.E.embed (W:=W) R hp hk le_rfl).low (R.index r) w /
      (P.D.embed (W:=W) R hp hk le_rfl).high (R.index r) P.ρ w,
      (P.D.embed (W:=W) R hp hk le_rfl).high (R.index r) P.ρ w),w.2.2) = _
    rw [P.D.embed_high (W:=W) R hp hk le_rfl,P.E.embed_low (W:=W) R hp hk le_rfl]
    rfl
  have h := Q.jets hK
  rw [hv] at h
  exact h.change (.of_forall fun y i hi => congrFun (cleanBG_dep i hi) y)

end Hilbert16.Flags.Layout.Comparable

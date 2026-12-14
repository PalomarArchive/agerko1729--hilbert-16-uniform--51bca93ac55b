module

public import Hilbert16.Flags.Displaced
public import Hilbert16.Interior.LinkStrongComparable
public import Hilbert16.Transfer.Release.Certified

@[expose] public section

/-! # Independent displacements of the two ordered clocks -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
section
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {r : Fin (n+1)}
  {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I} {F : Cluster.Family M J}

namespace View.Clock
variable (A : V.Clock) (s : Fin (n+1)) (ρ : ℝ)

def vary : V.shift.Clock where
  c := A.c
  dep := A.dep
  a u := A.high s ρ (u.2.1,shiftOrd u)
  analytic u hu := by
    have ht (j : Fin (n+1)) : AnalyticAt ℂ (fun p : Y × Point n Y => p.2.1 j) u :=
      ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        (analyticAt_fst.comp analyticAt_snd)
    exact (analyticAt_const.mul (ht _)).add ((Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_const.mul (ht j)).add ((A.analytic _ hu.2).comp (analytic_shiftOrd u)))

theorem vary_high (x : Point n (Y × Point n Y)) :
    (A.vary s ρ).high s ρ x = A.high s ρ (shiftPoint x) := by
  simp only [high,low,vary,shiftPoint,shiftOrd,below,Prod.fst_add,Prod.snd_add,
    Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

end View.Clock

namespace SmallSlope
variable (P : SmallSlope V F) {t : Fin (n+1)} {B e : ℝ}

def vary : SmallSlope V.shift (shiftCluster F) where
  s := P.s
  lt := P.lt
  dep := P.dep
  D := P.D.vary r P.ρ
  E := P.E.vary P.s P.σ
  ρ := P.ρ
  σ := P.σ
  rate := P.rate
  slow := P.slow
  R := P.R
  admits := ⟨P.admits.rates,P.admits.fast⟩

theorem vary_value : P.vary.value = P.value ∘ shiftPoint := by
  funext x
  change F.endpt (((P.E.vary P.s P.σ).high P.s P.σ x / (P.D.vary r P.ρ).high r P.ρ x,
    (P.D.vary r P.ρ).high r P.ρ x),shiftOrd x.2) = _
  rw [P.E.vary_high,P.D.vary_high]
  rfl

end SmallSlope
end

variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {r : Fin (n+1)}
  {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I} {F : Cluster.Family M J}

namespace SmallSlope
variable (P : SmallSlope V F) {t : Fin (n+1)} {B e : ℝ}
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot] {y : Y}

theorem strong (hj : J ∈ 𝓝 y) (ht : P.Saturated t) (hb : P.Window t B) (he : F.Reach e) :
    L.Displaced bg y P.value F.zeroth := by
  have hs : P.vary.Saturated t := ⟨ht.lt,ht.dep,ht.split⟩
  have hw : P.vary.Window t B := ⟨hb.1,fun _ h => hb.2 _ h.1⟩
  have hr : (shiftCluster (n := n) F).Reach e := ⟨he.pos,fun _ h => he.fits _ h.2⟩
  obtain ⟨D,hd,hc,hg,hsd⟩ := hs.side_family hw hr
  exact ⟨D,⟨_,shiftDomain_mem hj,hg.development hsd,hg.clean⟩,EventuallyEq.of_eq (hd.trans P.vary_value),EventuallyEq.of_eq hc⟩

end SmallSlope
end Hilbert16.Flags.Layout

module

public import Hilbert16.Flags.StrongValue
public import Hilbert16.Flags.ModelFamily

@[expose] public section

/-! Independent displacements of a one-rate transfer are absorbed into its ordinary analytic data. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {J : Set Y}

lemma analytic_shiftOrd (u : Y × Point n Y) : AnalyticAt ℂ shiftOrd u :=
  analyticAt_fst.add (analyticAt_snd.comp analyticAt_snd)

def shiftDomain (n : ℕ) (J : Set Y) : Set (Y × Point n Y) := Prod.fst ⁻¹' J ∩ shiftOrd ⁻¹' J

lemma shiftDomain_mem (hj : J ∈ 𝓝 y) : shiftDomain n J ∈ 𝓝 (y,0) := by
  have hs := (analytic_shiftOrd (y,(0 : Point n Y))).continuousAt.tendsto
  simp only [shiftOrd,Prod.snd_zero,add_zero] at hs
  exact inter_mem (continuous_fst.continuousAt.tendsto hj) (hs hj)

namespace Model
variable (P : L.Model bg J)

def offset (u : Y × Point n Y) := P.action (u.2.1,shiftOrd u)

lemma analytic_offset {u : Y × Point n Y} (hu : u ∈ shiftDomain n J) : AnalyticAt ℂ P.offset u := by
  have ht (j : Fin (n+1)) : AnalyticAt ℂ (fun p : Y × Point n Y => p.2.1 j) u :=
    ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_snd)
  exact (analyticAt_const.mul (ht _)).add ((Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.mul (ht j)).add ((P.affine _ hu.2).comp (analytic_shiftOrd u)))

def shift : L.Model (liftBG bg (Point n Y)) (shiftDomain n J) where
  r := P.r
  c := P.c
  γ := P.γ
  ρ := P.ρ
  pos := P.pos
  rate := P.rate
  dep := P.dep
  support := P.support
  a := P.offset
  endpt := fun w => P.endpt (w.1,shiftOrd w.2)
  g := fun v u m => P.g v u m ∘ shiftOrd
  E := P.E
  background j u hu := (P.background j _ hu.1).comp analyticAt_fst
  affine _ hu := P.analytic_offset hu
  analytic v u h m t ht := (P.analytic v u h m _ ht.2).comp (analytic_shiftOrd t)
  bound v u h m _ ht := P.bound v u h m _ ht.2
  endpoint u Q hq hk := by
    obtain ⟨K,hK,hc,hm⟩ := hk
    have hs : shiftOrd '' K ⊆ J := by rintro _ ⟨x,hx,rfl⟩; exact (hK hx).2
    obtain ⟨⟨C,hC⟩,ha⟩ := P.endpoint (shiftOrd ∘ u) Q hq
      ⟨_,hs,hc.image (continuous_iff_continuousAt.mpr fun t => (analytic_shiftOrd t).continuousAt),
        hm.mono fun _ hx => mem_image_of_mem _ hx⟩
    refine ⟨⟨C,?_⟩,ha⟩
    filter_upwards [hC] with t ht
    have hu : AnalyticAt ℂ (fun w : ℂ × (Y × Point n Y) => (w.1,shiftOrd w.2)) (Q t,u t) :=
      analyticAt_fst.prod ((analytic_shiftOrd (u t)).comp_of_eq analyticAt_snd rfl)
    exact ⟨ht.1.comp_of_eq hu rfl,ht.2⟩

lemma shift_action (x : Point n (Y × Point n Y)) : P.shift.action x = P.action (shiftPoint x) := by
  simp only [action,charge,shift,offset,shiftPoint,shiftOrd,below,Prod.fst_add,Prod.snd_add,
    Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem strong [l.NeBot] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hj : J ∈ 𝓝 y) : L.StrongValue bg y P.value P.base := by
  refine (P.shift.germ (shiftDomain_mem hj)).congr (Eventually.of_forall fun x => ?_) .rfl
  rw [value,P.shift_action]
  rfl

end Model
end Hilbert16.Flags.Layout



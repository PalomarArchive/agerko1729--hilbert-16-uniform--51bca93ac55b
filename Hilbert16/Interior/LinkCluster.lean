module

public import Hilbert16.Transfer.Comparable.Certified
public import Hilbert16.Flags.StrongModel

@[expose] public section

/-! # Analytic change of the ordinary parameters of a cluster family -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Transfer.Cluster.Family
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {I : Type*} {M : Letters I} {J : Set Y} (F : Family M J)
    {V : Set X} {k : X → Y} (ho : IsOpen V) (hk : AnalyticOnNhd ℂ k V) (hm : MapsTo k V J)

def reindex : Family M V where
  A := F.A
  M := F.M
  B := F.B
  g := F.g ∘ k
  u := F.u ∘ k
  openJ := ho
  hg i _ h := (F.hg i _ (hm h)).comp (hk _ h)
  hu _ h := (F.hu _ (hm h)).comp (hk _ h)
  fits _ h := F.fits _ (hm h)
  small _ h := F.small _ (hm h)

theorem reindex_value (c z : ℂ) (y : X) : (F.reindex ho hk hm).endpt ((c,z),y) = F.endpt ((c,z),k y) := rfl

theorem reindex_base (l) (c : ℂ) (y : X) :
    (F.reindex ho hk hm).coefficient l (c,y) = F.coefficient l (c,k y) := rfl

theorem reindex_admits {R : Rates F.A} (h : F.Admits R) : (F.reindex ho hk hm).Admits R :=
  ⟨h.letters,h.positive⟩

end Hilbert16.Transfer.Cluster.Family

namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {J : Set Y} {r : Fin (n+1)}

theorem shiftDomain_open (h : IsOpen J) : IsOpen (shiftDomain n J) :=
  (h.preimage continuous_fst).inter (h.preimage (continuous_iff_continuousAt.mpr fun x =>
    (analytic_shiftOrd x).continuousAt))

namespace View

theorem shift (P : L.View bg J r) : L.View (liftBG bg (Point n Y)) (shiftDomain n J) r :=
  ⟨P.dep,fun i _ h => (P.analytic i _ h.1).comp analyticAt_fst⟩

variable {P : L.View bg J r} (A : P.Clock) (ρ : ℝ)

def Clock.offset (u : Y × Point n Y) := A.high r ρ (u.2.1,shiftOrd u)

theorem Clock.analytic_offset {u : Y × Point n Y} (hu : u ∈ shiftDomain n J) : AnalyticAt ℂ (A.offset ρ) u := by
  have ht (j : Fin (n+1)) : AnalyticAt ℂ (fun p : Y × Point n Y => p.2.1 j) u :=
    ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_snd)
  exact (analyticAt_const.mul (ht _)).add ((Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.mul (ht j)).add ((A.analytic _ hu.2).comp (analytic_shiftOrd u)))

def Clock.shift : P.shift.Clock := ⟨A.c,A.offset ρ,fun _ hu => A.analytic_offset ρ hu,A.dep⟩

theorem Clock.shift_high (x : Point n (Y × Point n Y)) :
    (A.shift ρ).high r ρ x = A.high r ρ (shiftPoint x) := by
  simp only [high,low,Clock.shift,offset,shiftPoint,shiftOrd,below,Prod.fst_add,Prod.snd_add,
    Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem Clock.shift_low (x : Point n (Y × Point n Y)) :
    (A.shift 0).low r x = A.low r (shiftPoint x) := by
  simpa only [high,Complex.ofReal_zero,zero_mul,zero_add] using A.shift_high 0 x

end View
end Hilbert16.Flags.Layout

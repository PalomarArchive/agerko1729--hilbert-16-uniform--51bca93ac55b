module

public import Hilbert16.Interior.LinkStrongSmall
public import Hilbert16.Transfer.Rapid.Certified

@[expose] public section

/-! Displacing the clocks and parameters in the expansion of an
endpoint with fast damping. -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {r : Fin (n+1)}
  {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I} {F : Cluster.Family M J}

namespace SmallSlope
open Cluster.Rapid
variable (P : SmallSlope V F) {t : Fin (n+1)} {B : ℝ} (S : Scheme F P.R.ω)

def rapidShift : Scheme (shiftCluster (n := n) F) P.vary.R.ω :=
  ⟨S.toLayers,S.large,S.e,S.room,fun _ h => S.fits _ h.2⟩

theorem vary_rapid : P.vary.rapidValue (P.rapidShift S) = P.rapidValue S ∘ shiftPoint := by
  funext x
  change F.endpt (((P.D.vary r P.ρ).high r P.ρ x / (P.E.vary P.s P.σ).high P.s P.σ x,
    (P.E.vary P.s P.σ).high P.s P.σ x),shiftOrd x.2) = _
  rw [P.E.vary_high,P.D.vary_high]
  rfl

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot] {y : Y}

theorem displaced_rapid (hj : J ∈ 𝓝 y) (ht : P.Saturated t) (hb : P.Window t B) :
    L.Displaced bg y (P.rapidValue S) S.origin := by
  have hs : P.vary.Saturated t := ⟨ht.lt,ht.dep,ht.split⟩
  have hw : P.vary.Window t B := ⟨hb.1,fun _ h => hb.2 _ h.1⟩
  obtain ⟨D,hd,hc,hg,hsd⟩ := hs.rapid_family (P.rapidShift S) hw
  exact ⟨D,⟨_,shiftDomain_mem hj,hg.development hsd,hg.clean⟩,
    EventuallyEq.of_eq (hd.trans (P.vary_rapid S)),EventuallyEq.of_eq hc⟩

end SmallSlope
end Hilbert16.Flags.Layout

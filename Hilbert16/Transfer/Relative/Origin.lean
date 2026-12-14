module

public import Hilbert16.Transfer.Relative.Meromorphic

@[expose] public section

/-! Identification of the constant Gevrey coefficient and
the zero-prefix pole germ on ordinary space. -/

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

lemma jet_origin : h.jet 0 0 0 0 0 = F.zeroth := by
  funext y
  unfold jet zeroth pole
  refine tsum_congr fun w => ?_
  have ha : h.atom 0 0 0 0 w = fun c => part 0 0 c (L.costs w) := by
    funext c; simp [atom,Grid.charge,Prod.mk_zero_zero]
  have hf := ((h.center_spread w).project F.B.pos).1.continuousAt
  have hl : limUnder (𝓝[≠] (0:ℂ)) (fun c => part 0 0 c (L.costs w)) = part 0 0 0 (L.costs w) :=
    (hf.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  simp [jetWord,poleTerm,Slow.Taylor.term,filled,Slow.Taylor.fill,ha,hl]

lemma packet_origin (y : Y) : h.jetPacket 0 0 0 0 (0,y) = F.zeroth y := by
  unfold jetPacket
  rw [tsum_eq_single 0 (fun j hj => by simp [jetEntry,hj]),jetEntry,pow_zero,mul_one,h.jet_origin]

end Small
end Family
end Hilbert16.Transfer.Cluster

namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}


open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Relative
variable {S : ℂ × Y → ℂ} {G : ℕ → Y → ℂ}

open Gevrey
variable {δ B' d : ℝ}

variable {H : ℕ → Point n Y → ℂ} {C K' : ℝ}


variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {o : Prop}
variable {P} (ht : P.Saturated t) (hB : P.Window t B') {e : ℝ} (he : F.Reach e)
include ht hB he

theorem Saturated.supports_piece (hi : t ≤ i) (hu : i < r) (hq : q ≤ i) (a b j : ℕ) :
    P.Supports (P.pull t q (P.admits.regularPiece a b j)) i.isLt (a=0∧b=0∧j=0) F.zeroth := by
  have hf := P.admits.profile he a b j
  by_cases hz : a=0∧b=0∧j=0
  · obtain ⟨rfl,rfl,rfl⟩ := hz
    have ha : P.admits.jet (P.admits.count 0) 0 0 0 0 = F.zeroth := by
      rw [P.admits.count_zero,P.admits.jet_origin]
    rw [← ha]
    refine ht.supports_profile hB hi hu hq hf ?_
    intro _ i hi hu q hq β m _ A B U p T ord K h hs k hk y hy ho
    have hp : P.pull t q (P.admits.regularPiece 0 0 0) = P.pieceAt t q 0 0 0 := by
      funext x; simp [pull,Cluster.Family.Small.regularPiece,pieceAt]
    rw [ha,hp]; exact ht.pieceLimit h hs.1 hi hu hq hk hy ho
  exact (ht.supports_profile hB hi hu hq hf (o := False) False.elim).produces.supports hz

end SmallSlope
end Hilbert16.Flags.Layout

module

public import Hilbert16.Transfer.Freeze.Spin
public import Hilbert16.Transfer.Release.Soft

@[expose] public section

/-! Uniform freezing at the turning rate of both kinds of packets. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.SmallSlope
open Transfer Moving Cluster.Residue
variable {α β Y : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i q t r : Fin (n+1)} {B' δ M η e : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {V : L.View bg J r} {I : Type*} {D : Cluster.Letters I} {F : Cluster.Family D J}
  {P : SmallSlope V F} {H : Point n Y → ℂ}

open Relative
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  (ht : P.Saturated t) (hs : ∀ A ≥ M,P.SafeBook A) (hb : P.Window t B')
  (hl : L.child t ≤ i) (hu : i < t) (hq : q ≤ i)
include ht hs hb hl hu hq

theorem Saturated.freezing_soft (he : F.Reach e) (hδ : Room (P.admits.speed e) B' δ t.val)
    (hv : P.s ≤ i) (a b : ℕ) : L.FreezingOn M bg J i (P.soft t q δ a b) :=
  ht.freezing_approx hl F.openJ hs hb hu hq
    ((P.feed_zero (P.damp_plain hv) (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2))).prod (P.feed_ord F.openJ _))
    (P.admits.packetColumn he a b) hδ.pos hδ.one

end Hilbert16.Flags.Layout.SmallSlope

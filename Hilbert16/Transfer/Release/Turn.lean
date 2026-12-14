module

public import Hilbert16.Transfer.Release.Soft

@[expose] public section

/-! At the turning collar of a packet the smooth truncation
has smaller error than every exponential order. -/

noncomputable section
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


variable {e C : ℝ} {o : Prop} {g : Y → ℂ}


variable {P} (ht : P.Saturated t) (hB : P.Window t B') (he : F.Reach e)
  (hδ : Room (P.admits.speed e) B' δ t.val) (hh : P.s ≤ t)
include ht hB he hδ hh

theorem Saturated.flat_normal (hq : q ≤ t) (a b : ℕ) : P.Flat t (P.normal t q a b) (P.soft t q δ a b) := by
  intro β m _ A B U p T ord K h hs ε hε d
  let X := P.admits.packetColumn he a b
  have hv := hε.annulus
  have ho := ht.order_le (T := T) (L.child_lt ht.dep).le le_rfl hδ.pos (mul_nonneg X.base hB.1.le) hδ.one
  refine collar_estimate hε (by linarith [hδ.pos] : 0 < δ/8) (C := 5*X.C) ?_ d
  filter_upwards [ho.filter_mono hv,(ht.window hB h hs.1 ht.lt hq).filter_mono hv, ht.contact h hs.1 hq hε,
    (ht.pieceMargin h hs.1 le_rfl ht.lt hq).filter_mono hv,(ht.slope_tiny h hs.1 le_rfl ht.lt hq).filter_mono hv,
    (damp_mem h hs.1 hh).filter_mono hv] with x ho hx hc hm hh' hy
  rw [Pi.sub_apply,P.soft_eq]
  refine X.compare hx hy ho fun k => ?_
  have hv := hc.disc (d := T.eval ord (P.slopeAt t q) x) hm (by rw [sub_self,norm_zero]; linarith [hm.positive])
  exact P.admits.packet_error he (P.admits.count_covers a) hy.2 (mem_ball_zero_iff.mp hy.1).le hh'.1 hh'.2 hv b k

end SmallSlope
end Hilbert16.Flags.Layout

module

public import Hilbert16.Transfer.Slopes.UnitHol
public import Hilbert16.Transfer.Slopes.Fix
public import Hilbert16.Transfer.Residue.Leading

@[expose] public section

/-! The untruncated packet is a regular row until the first
of the damping and slope variables is released. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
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


def packetAt (t q : Fin (n+1)) (a b : ℕ) (x : Point n Y) :=
  P.admits.packet a b ((P.slopeAt t q x,P.admits.damping (P.W x)),x.2)

variable {P} (ht : P.Saturated t) (h : T.Inputs bg J K ord) (hs : P.Prepared A)
  (hk : t ≤ i) (hi : i < r) (hv : P.s ≤ i) (hq : q ≤ i)
include ht h hs hk hi hv hq

lemma Saturated.packetReserve (N : ℕ) : ∀ᶠ x in T.points 0 (T.annulus i),
    P.admits.Reserve N (P.slit T ord t (P.unitAt q) x) (T.eval ord (P.slopeAt t q) x) (T.eval ord P.W x) := by
  have hu := ht.unitAt h hs hi hq
  filter_upwards [ht.reserve h hs hk hi hu hv N,ht.margin h hk hi hu] with x hx hw
  exact hx _ (by rw [slopeAt,sub_self,norm_zero]; exact (mul_pos two_pos hw.positive).le)

lemma Saturated.packetHol (a b : ℕ) : T.AnnularHol ord i (P.packetAt t q a b) := by
  have hu := ht.slope_hol h hs hi ((L.child_lt ht.dep).le.trans hk) hq
  have hg := P.E.high_joint h hv P.σ
  filter_upwards [hu,hg,ht.packetReserve h hs hk hi hv hq (P.admits.count a),
    (h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)] with x hu hg hx hy
  exact (P.admits.packet_hol hx.pos (P.admits.count_ok a) b _ ⟨hx.mem,h.subset hy⟩).comp_of_eq
    ((hu.prod (analyticAt_const.mul hg).cexp).prod analyticAt_snd) rfl

lemma Saturated.packetGrowth (a b : ℕ) :
    T.PoleSmall i (fun x => ‖T.eval ord (P.packetAt t q a b) x‖) := by
  have hc := ht.factor_small h hk hi (ht.unitAt h hs hi hq) (P.admits.count a)
  refine ((PoleSmall.const 2).mul hc).mono ?_
  filter_upwards [ht.packetReserve h hs hk hi hv hq (P.admits.count a),
    (h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)] with x hx hy
  rw [abs_of_nonneg (norm_nonneg _)]
  refine le_trans ?_ (le_abs_self _)
  have he := hx.tail (h.subset hy) (P.admits.count_ok a) b 0
  simp only [Finset.range_zero,Finset.sum_empty,sub_zero,Nat.cast_zero,neg_zero,zero_mul,zero_div,Real.exp_zero,mul_one] at he
  exact he

theorem Saturated.packetRegular (a b : ℕ) : T.RowRegular i (T.eval ord (P.packetAt t q a b)) :=
  (ht.packetHol h hs hk hi hv hq a b).regular h.band (hi.trans_le (Fin.le_last _))
    ((ht.packetGrowth h hs hk hi hv hq a b).growth (.of_forall fun _ => le_rfl))

theorem Saturated.packetLimit {l' : Filter (β × ℂ)} (hl : l' ≤ T.points 0 (T.annulus i))
    {y : Y} (hy : y ∈ K) (ho : Tendsto ord l' (𝓝 y)) :
    Tendsto (T.eval ord (P.packetAt t q 0 0)) l' (𝓝 (F.zeroth y)) := by
  have hp := ht.packetReserve h hs hk hi hv hq 0
  have hc := spin_small h hk (ht.unitAt h hs hi hq)
  exact P.admits.leading_limit (h.subset hy) ho (hc.mono_left hl) ((slow_large h hs hv).mono_left hl)
    ((hp.filter_mono hl).mono fun _ hx => ⟨_,hx⟩)

end SmallSlope
end Hilbert16.Flags.Layout

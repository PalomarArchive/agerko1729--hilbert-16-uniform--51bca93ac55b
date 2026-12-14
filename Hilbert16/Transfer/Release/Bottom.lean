module

public import Hilbert16.Transfer.Freeze.Soft
public import Hilbert16.Transfer.Release.Drop

@[expose] public section

/-! Extraction of the smooth packet at the first visible
scale of its damping or its inverse-height powers. -/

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


lemma room_down {v w : ℕ} (hv : Room C B' δ w) (hh : v ≤ w) : Room C B' δ v := by
  refine ⟨hv.base,hv.bound,hv.pos,?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.succ_le_succ hh)) (mul_nonneg hv.base hv.bound.le)) hv.pos.le).trans hv.small

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {P} (ht : P.Saturated t) (hB : P.Window t B') (he : F.Reach e)
  (hδ : Room (P.admits.speed e) B' δ t.val)
include ht hB he hδ

lemma Saturated.supports_term (hh : P.s ≤ t) (hk : L.child t < P.s) (hq : q < P.s) (a b j : ℕ) :
    P.Supports (P.softTerm t q δ a b j) P.s.isLt.le (j=0∧a=0∧b=0) F.zeroth := by
  have hi := (prev_lt P.slow_ne).trans_le hh
  let X := P.admits.jetColumn he a b j
  have hd := ht.supports_smooth hB (le_prev hk) hi (le_prev hq) X (room_down hδ hi.le)
  refine P.weighted j (hd.change (fun _ => trivial) ?_)
  rintro ⟨rfl,rfl,rfl⟩
  rw [P.admits.count_zero,P.admits.jet_origin]

lemma Saturated.supports_inner (hh : P.s ≤ L.child t) (hq : q ≤ L.child t) (a b : ℕ) :
    P.Supports (P.soft t q δ a b) (L.child t).isLt (a=0∧b=0) F.zeroth := by
  let X := P.admits.packetColumn he a b
  have hu := L.child_lt ht.dep
  let g := fun k y => P.admits.jetPacket (P.admits.count a) a b k (0,y)
  have hg (k) : (P.book (L.child t)).Plain J (L.proper bg) (P.packetJet a b k) (g k) :=
    (P.damp_plain hh).comp (fun _ hy => X.hol k _ ⟨by simp,hy⟩)
  have hc (hz : a=0∧b=0) : g 0 = F.zeroth := by
    obtain ⟨rfl,rfl⟩ := hz
    funext y; simp [g,P.admits.packet_origin]
  have hf : P.Coefficients t (L.child t) (P.scaled t q (P.packetJet a b)) X.C (X.K*B') :=
    ht.soft_columns hh hB he le_rfl hu hq
  have hv : P.Valid (L.child t) (P.soft t q δ a b) := ht.valid_soft hh hB he le_rfl hu hq hδ a b
  have hl (hz : a=0∧b=0) : P.Converges (L.child t) (P.soft t q δ a b) (g 0) := by
    rw [hc hz]; exact ht.converges_soft hh hB he le_rfl hu hq hδ hz
  have hd := supports_collect (fun _ hfr => ht.freezing_soft hfr hB le_rfl hu hq he hδ hh a b) hv hl (L.coeff_pos ht.dep)
    (ht.collect_cutoff hδ.pos X.pref (mul_nonneg X.base hB.1.le) hδ.one hf) (ht.shifted le_rfl hq hg)
  exact hd.change id hc

theorem Saturated.supports_soft (hh : P.s ≤ i) (hk : L.child t ≤ i) (hu : i < t) (hq : q ≤ L.child t) (a b : ℕ) :
    P.Supports (P.soft t q δ a b) i.isLt (a=0∧b=0) F.zeroth := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hk.eq_or_lt with rfl|hk
    · exact ht.supports_inner hB he hδ hh hq a b
    have hv : P.Valid i (P.soft t q δ a b) := ht.valid_soft hh hB he hk.le hu (hq.trans hk.le) hδ a b
    have hl : (a=0∧b=0) → P.Converges i (P.soft t q δ a b) F.zeroth :=
      ht.converges_soft hh hB he hk.le hu (hq.trans hk.le) hδ
    rcases hh.eq_or_lt with rfl|hh
    · exact supports_index (fun _ hfr => ht.freezing_soft hfr hB hk.le hu (hq.trans hk.le) he hδ le_rfl a b) 0 P.slow_origin P.slow_pos hv hl
        (ht.releases_soft hB he hδ hu.le hk.le (hq.trans hk.le) a b)
        (ht.supports_term hB he hδ hu.le hk (hq.trans_lt hk) a b)
    have hn := ((Fin.zero_le _).trans_lt hk).ne'
    exact supports_lift (fun _ hfr => ht.freezing_soft hfr hB hk.le hu (hq.trans hk.le) he hδ hh.le a b) hv hl (Supports.lower hn (ih _ (prev_lt hn) (le_prev hh) (le_prev hk) ((prev_lt hn).trans hu)))

end SmallSlope
end Hilbert16.Flags.Layout

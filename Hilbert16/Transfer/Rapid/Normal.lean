module

public import Hilbert16.Transfer.Rapid.Upper
public import Hilbert16.Transfer.Rapid.Bottom

@[expose] public section

/-! The rapid packet expansion for all orders of the
turning and slow scales. -/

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

open Cluster.Rapid
variable {I' : Type*} {M' : Cluster.Letters I'} {F' : Cluster.Family M' J}
  {C D : ℝ}
open Gevrey Relative
variable {δ : ℝ} {o : Prop} {g : Y → ℂ}


variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot]
    {P} (S : Scheme F' P.R.ω) (ht : P.Saturated t) (hB : P.Window t C)
include S ht hB

lemma Saturated.rapid_lower (hh : P.s ≤ t) (a : ℕ) :
    P.Supports (P.rapidAt S t (L.child t) a) t.isLt (a=0) S.origin := by
  obtain ⟨δ,hd⟩ := room S.speed_pos.le hB.1 t.val
  have hu := L.child_lt ht.dep
  have hn := ((Fin.zero_le _).trans_lt hu).ne'
  have hv : P.Valid t (P.rapidAt S t (L.child t) a) := ht.rapid_validAt S le_rfl ht.lt hh hu.le a
  have hl : (a=0) → P.Converges t (P.rapidAt S t (L.child t) a) S.origin :=
    ht.rapid_limitAt S le_rfl ht.lt hh hu.le
  have hf : P.Flat t (P.rapidAt S t (L.child t) a) (P.rapidSoft S t (L.child t) δ a) :=
    ht.rapid_flat S hB hd hh hu.le a
  rcases hh.lt_or_eq with hh|rfl
  · exact supports_flat (fun _ hfr => ht.freezing_rapidAt S hh.le le_rfl ht.lt hu.le hfr a) hv hl hf (Supports.lower hn
      (ht.rapid_soft S hB hd (le_prev hh) (le_prev hu) (prev_lt hn) le_rfl a))
  exact supports_index (fun _ hfr => ht.freezing_rapidAt S le_rfl le_rfl ht.lt hu.le hfr a) 0 P.slow_origin P.slow_pos hv hl
    (Releases.flat (ht.rapid_drop S hB hd le_rfl hu.le hu.le a) hf)
    (ht.rapid_term S hB hd le_rfl hu hu a)

theorem Saturated.rapid_normal (hi : max t P.s ≤ i) (hu : i < r) (a : ℕ) :
    P.Supports (P.rapidAt S t (P.finalUnit t) a) i.isLt (a=0) S.origin := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · by_cases h : t < P.s
      · simpa only [max_eq_right h.le,finalUnit,ite_eq_left h] using ht.rapid_upper S hB h (prev_lt P.slow_ne) a
      simpa only [max_eq_left (le_of_not_gt h),finalUnit,ite_eq_right h] using ht.rapid_lower S hB (le_of_not_gt h) a
    have hn := ((Fin.zero_le _).trans_lt hi).ne'
    have hv := (le_max_left _ _).trans hi.le
    have hw := (le_max_right _ _).trans hi.le
    have hq := (ht.final_lt.trans hi).le
    exact supports_lift (fun _ hfr => ht.freezing_rapidAt S hw hv hu hq hfr a) (ht.rapid_validAt S hv hu hw hq a) (ht.rapid_limitAt S hv hu hw hq)
      (Supports.lower hn (ih _ (prev_lt hn) (le_prev hi) ((prev_lt hn).trans hu)))

end SmallSlope
end Hilbert16.Flags.Layout

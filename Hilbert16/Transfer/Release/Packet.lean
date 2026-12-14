module

public import Hilbert16.Transfer.Release.Bottom

@[expose] public section

/-! A single choice of the last partial unit suffices on both
sides of the slow clock. -/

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


def finalUnit (t : Fin (n+1)) := if t < P.s then prev P.s else L.child t

variable {P}

lemma Releases.flat {κ : Type} {N : Index κ} {H : κ → Point n Y → ℂ} {W Z : Point n Y → ℂ}
    (hr : P.Releases N H i Z) (hf : P.Flat i W Z) : P.Releases N H i W := by
  intro d
  obtain ⟨s,hb,hd⟩ := hr d
  refine ⟨s,hb,?_⟩
  intro β m _ A B U p T ord K h hs edge he
  simpa only [sub_add_sub_cancel] using (hf T h hs he d).add (hd T h hs he)

variable (ht : P.Saturated t)
include ht

lemma Saturated.final_lt : P.finalUnit t < max t P.s := by
  unfold finalUnit
  split
  · exact (prev_lt P.slow_ne).trans_le (le_max_right t P.s)
  exact (L.child_lt ht.dep).trans_le (le_max_left t P.s)

lemma Saturated.full_unit [l.NeBot] : L.child r ≤ P.finalUnit t := by
  unfold finalUnit
  split
  · rename_i h
    exact le_prev (by simpa [max_eq_left h.le] using ht.child_lt)
  rename_i h
  have hh : L.child P.s ≤ L.child t := by
    rcases (le_of_not_gt h).lt_or_eq with h|rfl
    · exact (L.head_difference ht.dep P.dep h).1
    exact le_rfl
  by_contra! h
  have he := congrFun ht.split (L.child r)
  rw [Pi.sub_apply,(L.head_child P.dep).2 _ (hh.trans_lt h),(L.head_child ht.dep).2 _ h,sub_zero] at he
  exact (L.coeff_pos V.dep).ne' he

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hB : P.Window t B') (he : F.Reach e)
include hB he

lemma Saturated.supports_lower (hh : P.s ≤ t) (a b : ℕ) :
    P.Supports (P.normal t (L.child t) a b) t.isLt (a=0∧b=0) F.zeroth := by
  obtain ⟨δ,hd⟩ := room (P.admits.speed_pos he).le hB.1 t.val
  have hu := L.child_lt ht.dep
  have hn := ((Fin.zero_le _).trans_lt hu).ne'
  have hv : P.Valid t (P.normal t (L.child t) a b) := ht.valid_normal hh le_rfl ht.lt hu.le a b
  have hl : (a=0∧b=0) → P.Converges t (P.normal t (L.child t) a b) F.zeroth :=
    ht.converges_normal hh le_rfl ht.lt hu.le
  have hf : P.Flat t (P.normal t (L.child t) a b) (P.soft t (L.child t) δ a b) :=
    ht.flat_normal hB he hd hh hu.le a b
  rcases hh.lt_or_eq with hh|rfl
  · exact supports_flat (fun _ hfr => ht.freezing_normal le_rfl ht.lt hh.le hu.le hfr a b) hv hl hf (Supports.lower hn
      (ht.supports_soft hB he hd (le_prev hh) (le_prev hu) (prev_lt hn) le_rfl a b))
  exact supports_index (fun _ hfr => ht.freezing_normal le_rfl ht.lt le_rfl hu.le hfr a b) 0 P.slow_origin P.slow_pos hv hl
    (Releases.flat (ht.releases_soft hB he hd le_rfl hu.le hu.le a b) hf)
    (ht.supports_term hB he hd le_rfl hu hu a b)

theorem Saturated.supports_normal (hi : max t P.s ≤ i) (hu : i < r) (a b : ℕ) :
    P.Supports (P.normal t (P.finalUnit t) a b) i.isLt (a=0∧b=0) F.zeroth := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · by_cases h : t < P.s
      · simpa only [max_eq_right h.le,finalUnit,ite_eq_left h] using ht.supports_upper hB he h (prev_lt P.slow_ne) a b
      simpa only [max_eq_left (le_of_not_gt h),finalUnit,ite_eq_right h] using ht.supports_lower hB he (le_of_not_gt h) a b
    have hn := ((Fin.zero_le _).trans_lt hi).ne'
    have hv := (le_max_left _ _).trans hi.le
    have hw := (le_max_right _ _).trans hi.le
    have hq := (ht.final_lt.trans hi).le
    exact supports_lift (fun _ hfr => ht.freezing_normal hv hu hw hq hfr a b) (ht.valid_normal hw hv hu hq a b) (ht.converges_normal hw hv hu hq)
      (Supports.lower hn (ih _ (prev_lt hn) (le_prev hi) ((prev_lt hn).trans hu)))

end SmallSlope
end Hilbert16.Flags.Layout

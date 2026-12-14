module

public import Hilbert16.Transfer.Freeze.Profile
public import Hilbert16.Transfer.Relative.Lower
public import Hilbert16.Transfer.Relative.Compare

@[expose] public section

/-! Complete realization of a meromorphic relative profile.
Between the fast and turning scales the smaller partial-unit
terms are restored by relative differentiation. -/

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

variable {H : ℕ → Point n Y → ℂ} {C K' : ℝ}


variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {o : Prop}
variable {P} (ht : P.Saturated t) (hB : P.Window t B')
include ht hB

lemma Saturated.supports_turn (hq : q ≤ t) (X : Profile P.R J S G)
    (hc : o → P.Converges t (P.pull t q S) (G 0)) :
    P.Supports (P.pull t q S) t.isLt o (G 0) := by
  obtain ⟨δ,hd⟩ := room X.base hB.1 t.val
  have hl := L.child_lt ht.dep
  have hn := ((Fin.zero_le _).trans_lt hl).ne'
  have he := hd.next (prev_val_eq hn)
  have hv : P.Valid t (P.pull t q S) := ht.valid_profile le_rfl ht.lt hq X
  have hf : P.Flat t (P.pull t q S) (P.smoothAt t q δ G) := ht.flat_profile hB X hd hq
  rcases hq.lt_or_eq with hq|rfl
  · have hh := ht.supports_smooth hB (le_prev hl) (prev_lt hn) (le_prev hq) (X.toColumn.act 0) he
    rw [action_zero] at hh
    exact supports_flat (fun _ hfr => ht.freezing_profile le_rfl ht.lt hq.le F.openJ hfr X) hv hc hf ((Supports.lower hn hh).imp (fun _ => trivial))
  refine supports_taylor (fun _ hfr => ht.freezing_profile le_rfl ht.lt le_rfl F.openJ hfr X) hv (P.perturb_positive _) (TaylorStep.flat (ht.taylor_smooth hl.le le_rfl hB X.toColumn hd) hf) hc ?_
  intro k
  have hk := ht.supports_smooth hB (le_prev hl) (prev_lt hn) le_rfl (X.toColumn.act k) he
  refine (Supports.lower hn hk).change (fun _ => trivial) ?_
  rintro ⟨rfl,_⟩; rw [action_zero]

theorem Saturated.supports_profile (hi : t ≤ i) (hu : i < r) (hq : q ≤ i) (X : Profile P.R J S G)
    (hc : o → ∀ i, t ≤ i → i < r → ∀ q ≤ i, P.Converges i (P.pull t q S) (G 0)) :
    P.Supports (P.pull t q S) i.isLt o (G 0) := by
  induction i using WellFoundedLT.induction generalizing q G S o with
  | ind i ih =>
    have hl : o → P.Converges i (P.pull t q S) (G 0) := fun ho => hc ho i hi hu q hq
    rcases hi.eq_or_lt with rfl|hi
    · exact ht.supports_turn hB hq X hl
    have hn := ((Fin.zero_le _).trans_lt hi).ne'
    have hh := prev_lt hn
    have hv : P.Valid i (P.pull t q S) := ht.valid_profile hi.le hu hq X
    rcases hq.lt_or_eq with hq|rfl
    · exact supports_lift (fun _ hfr => ht.freezing_profile hi.le hu hq.le F.openJ hfr X) hv hl (Supports.lower hn (ih _ hh (le_prev hi) (hh.trans hu) (le_prev hq) X hc))
    refine supports_taylor (fun _ hfr => ht.freezing_profile hi.le hu le_rfl F.openJ hfr X) hv (P.perturb_positive _) (ht.taylor_profile hi.le hu X) hl ?_
    intro k
    have hk := ih _ hh (le_prev hi) (hh.trans hu) le_rfl (X.next k) (o := k=0∧o) (by
      rintro ⟨rfl,ho⟩; rw [diff_zero,action_zero]; exact hc ho)
    refine (Supports.lower hn hk).change id ?_
    rintro ⟨rfl,_⟩; rw [action_zero]

end SmallSlope
end Hilbert16.Flags.Layout

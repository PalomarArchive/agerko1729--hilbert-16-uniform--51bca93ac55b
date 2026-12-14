module

public import Hilbert16.Transfer.Relative.Join

@[expose] public section

/-! Below the turning scale the smooth truncations survive
successive partial-unit substitutions down to the first child. -/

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


variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

lemma prev_val_eq (hi : i ≠ 0) : (prev i).val+1 = i.val := by
  have hv : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
  unfold prev; simp only; omega

variable {P} (ht : P.Saturated t) (hB : P.Window t B')
include ht hB

theorem Saturated.supports_smooth (hi : L.child t ≤ i) (hu : i < t) (hq : q ≤ i)
    (X : Column J G) (hδ : Room X.K B' δ i.val) : P.Supports (P.smoothAt t q δ G) i.isLt True (G 0) := by
  induction i using WellFoundedLT.induction generalizing q G with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact ht.collect_smooth hB X hδ hq
    have hn := ((Fin.zero_le _).trans_lt hi).ne'
    have hh := prev_lt hn
    have he := hδ.next (prev_val_eq hn)
    have hv : P.Valid i (P.smoothAt t q δ G) := ht.valid_smooth hB hi.le hu hq X hδ
    have hl : P.Converges i (P.smoothAt t q δ G) (G 0) := ht.converges_smooth hB hi.le hu hq X hδ
    rcases hq.lt_or_eq with hq|rfl
    · have he' : Room X.K B' δ (prev i).val := by
        refine ⟨X.base,hB.1,hδ.pos,?_⟩
        rw [prev_val_eq hn]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_succ _)) (mul_nonneg X.base hB.1.le)) hδ.pos.le).trans hδ.small
      exact supports_lift (fun _ hfr => ht.freezing_smooth hfr hB hi.le hu hq.le X hδ) hv (fun _ => hl)
        (Supports.lower hn (ih _ hh (le_prev hi) (hh.trans hu) (le_prev hq) X he'))
    refine supports_taylor (fun _ hfr => ht.freezing_smooth hfr hB hi.le hu le_rfl X hδ) hv (P.perturb_positive _) (ht.taylor_smooth hi.le hu.le hB X hδ) (fun _ => hl) ?_
    intro k
    have hk := ih _ hh (le_prev hi) (hh.trans hu) le_rfl (X.act k) he
    refine (Supports.lower hn hk).change (fun _ => trivial) ?_
    rintro ⟨rfl,_⟩; rw [action_zero]

end SmallSlope
end Hilbert16.Flags.Layout

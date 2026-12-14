module

public import Hilbert16.Flags.FeedLimit

@[expose] public section

/-! Lexicographically nonnegative monomials provide concentrated inputs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Exponent
variable {q : ℕ} {e : Exponent (q+1)}

lemma head_nonneg (h : 0 ≤ e) : 0 ≤ head e :=
  le_of_not_gt (fun hn => h.not_gt (lt_iff.mpr (Or.inl hn)))

lemma tail_nonneg (h : 0 ≤ e) (hz : head e = 0) : 0 ≤ tail e :=
  le_of_not_gt (fun hn => h.not_gt (lt_iff.mpr (Or.inr ⟨hz,hn⟩)))

end Hilbert16.Flags.Exponent

namespace Hilbert16.Transfer.Tree
open Flags Exponent
variable {n q : ℕ} {Y : Type}

theorem clean_zero : (0 : Tree n Y q).Clean := by
  induction q with
  | zero => rfl
  | succ q ih => exact ⟨fun _ h => h.elim,ih⟩

theorem center_atom (h : q ≤ n+1) (e : Exponent q) (f : Y → ℂ) :
    (atom h e f).centerValue = if 0 = e then f else 0 := by
  rw [center_array,atom_array]

theorem clean_atom (h : q ≤ n+1) {e : Exponent q} (he : 0 ≤ e) (f : Y → ℂ) :
    (atom h e f).Clean := by
  induction q with
  | zero => trivial
  | succ q ih =>
    constructor
    · rintro _ ⟨_,rfl⟩
      exact head_nonneg he
    rw [atom_next]
    split
    · rename_i hz
      exact ih _ (tail_nonneg he hz.symm)
    exact clean_zero

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout
open Transfer Generated Exponent
variable {α : Type*} {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y}

theorem concentrates_atom (h : q ≤ n+1) {e : Exponent q} (he : 0 ≤ e)
    {g : Y → ℂ} (hg : ∀ y ∈ J, ContinuousAt g y) :
    ∀ᶠ A in atTop, L.ConcentratesAll A bg J (Tree.atom h e g) h := by
  induction q with
  | zero => exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  | succ q ih =>
    let h' := (Nat.le_succ _).trans h
    have hc : ∀ᶠ A in atTop, L.ConcentratesAll A bg J ((Tree.atom h e g).next 0) h' := by
      rw [Tree.atom_next]
      split
      · rename_i hz
        exact ih h' (tail_nonneg he hz.symm)
      filter_upwards [] with A
      intro β m _ B U p T ord K hi
      exact T.concentrates_zero _
    filter_upwards [hc,eventually_gt_atTop (0:ℝ),eventually_buffers (extend h e)] with A hc hA hb
    intro β m _ B U p T ord K hi
    refine ⟨?_,hc T hi⟩
    intro k hk y hy ho
    have ht := (hg y (hi.subset hy)).tendsto.comp ho
    rw [Tree.center_atom,T.atom_eval]
    rcases he.eq_or_lt with rfl|he
    · simpa using ht
    rw [ite_eq_right he.ne]
    have hz := (T.character_small h hA he hb 0).mono_left (hk.trans (T.annulus_zone _ _))
    have hh := hz.mul ht
    rw [zero_mul] at hh
    exact hh

end Hilbert16.Flags.Layout

module

public import Hilbert16.Flags.NearInterior
public import Hilbert16.Flags.CenterExtension

@[expose] public section

/-! The first strictly positive gap can always be taken
on the slowest scale, even for signed off-axis supports. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Exponent

def slowest : (n : ℕ) → ℝ → Exponent (n+1)
  | 0,v => cons v 0
  | n+1,v => cons 0 (slowest n v)

theorem slowest_apply (n : ℕ) (v : ℝ) (i : Fin (n+1)) :
    ofLex (slowest n v) i = if i = Fin.last n then v else 0 := by
  induction n with
  | zero => rw [Fin.eq_zero i];rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [slowest,cons]
    rw [slowest,cons]
    change ofLex (slowest n v) j = _
    rw [ih,← Fin.succ_last n]
    simp only [Fin.succ_inj]

theorem slowest_axis (n : ℕ) (v : ℝ) (i : Fin (n+1)) :
    Layout.Moving.coefficients (slowest n v) i = if i = 0 then v else 0 := by
  rw [Layout.Moving.coefficients,slowest_apply,← Fin.rev_zero]
  simp only [Fin.rev_inj]

end Hilbert16.Flags.Exponent

namespace Hilbert16.Transfer.Tree
open Flags Exponent
variable {Y : Type} {n q : ℕ} {J : Set Y} {D : Tree n Y (q+1)}

lemma Cleared.zero_terminal {D : Tree n Y 0} (hc : D.Cleared J 0) (hv : EqOn D.centerValue 0 J) : D.Null J := by
  cases D with
  | pair F =>
    intro w y hy σ
    cases w with
    | nil =>
      cases σ
      · exact (hc.agrees hy).trans (hv hy)
      exact hv hy
    | cons _ _ => rfl

theorem Legal.slowest_gap [NormedAddCommGroup Y] [NormedSpace ℂ Y] (h : D.Legal J) (hc : D.Cleared J 0)
    (hv : EqOn D.centerValue 0 J) :
    ∃ v > 0,∃ d,First J D (slowest q v) 0 d := by
  induction q with
  | zero =>
    cases D with
    | step F S H =>
      obtain ⟨δ,hd,hg⟩ := S.finite.gap
      let v := δ/2
      have hp : 0 < v := half_pos hd
      have hh {t} (ht : 0 < t) (he : t ≤ v) : H t = 0 :=
        h.1 _ fun hx => (he.trans_lt (half_lt_self hd)).not_ge (hg _ hx ht)
      refine ⟨v,hp,3*(budget S v).card+1+0,.step ?_ ?_⟩
      · intro t ht
        rcases lt_trichotomy t 0 with hs|rfl|hs
        · exact hc.below hs
        · exact hc.next.zero_terminal hv
        rw [hh hs ht.le];exact null_zero _
      rw [hh hp le_rfl]
      exact First.tip 0
  | succ q ih =>
    cases D with
    | step F S H =>
      obtain ⟨v,hp,d,hd⟩ := ih (h.2 0) hc.next hv
      exact ⟨v,hp,3*(budget S 0).card+1+d,.step (fun _ ht => hc.below ht) hd⟩

end Hilbert16.Transfer.Tree



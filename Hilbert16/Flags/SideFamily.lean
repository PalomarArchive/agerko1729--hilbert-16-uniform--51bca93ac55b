module

public import Hilbert16.Flags.SideCollect

@[expose] public section

/-! The analytic and one-rate input trees can use the same
root and support for the collar and the side estimates. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}

namespace Model
variable (P : L.Model bg J)

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot] {i : Fin (n+1)}

def BuildsSide (v : ℕ) (i : Fin (n+1)) (F : Point n Y → ℂ) : Prop :=
  ∃ D : Tree n Y (i.val+1), P.Checked v F D i.isLt ∧ L.SideTree bg J D i.isLt

omit [IsScalarTower ℝ ℂ Y] [l.NeBot] in
lemma lower_side {v F} (hi : i ≠ 0) (hc : P.BuildsSide v (prev i) F) :
    ∃ D : Tree n Y i.val, P.Checked v F D i.isLt.le ∧ L.SideTree bg J D i.isLt.le := by
  have ht : (prev i).val+1 = i.val := by have h : i.val ≠ 0 := fun h => hi (Fin.ext h); unfold prev; simp only; omega
  have h : ∀ q (hq : q ≤ n+1), (prev i).val+1 = q → ∃ D : Tree n Y q, P.Checked v F D hq ∧ L.SideTree bg J D hq := by
    rintro q hq rfl
    exact hc
  exact h _ _ ht

lemma checked_side_row (v : ℕ) (hi : L.child P.r ≤ i) (hr : i < P.r) : P.BuildsSide v i (P.row i v) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨_,P.checked_released v,P.side_released v⟩
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have hp := prev_lt hz
    obtain ⟨D,hd,hs⟩ := P.lower_side hz (ih _ hp (le_prev hi) (hp.trans hr))
    exact ⟨_,P.checked_row_nodes v hi hr D hd,SideTree.index _ (fun _ hk _ => (P.side_peel hr hi v D hd.eq).mono hk)
      (fun _ => hs)⟩

lemma checked_side (hi : P.r ≤ i) : P.BuildsSide 0 i P.value := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · have hl := L.child_lt P.dep
      have hz := ((Fin.zero_le _).trans_lt hl).ne'
      choose D hd hs using (fun v => P.lower_side hz (P.checked_side_row v (le_prev hl) (prev_lt hz)))
      exact ⟨_,P.checked_rate_nodes D hd,
        SideTree.index _ (fun K hk hc => (P.restrict hk).side_actions hc D (fun v => (hd v).eq)) hs⟩
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    obtain ⟨D,hd,hs⟩ := P.lower_side hz (ih _ (prev_lt hz) (le_prev hi))
    exact ⟨_,P.checked_above_nodes hi D hd,
      SideTree.index _ (fun _ hk _ => (SideFit.single_zero D hd.eq (P.side_value hi.le)).mono hk) (fun _ => hs)⟩

theorem side_family : ∃ D, L.Family bg J D ∧ D.root = P.value ∧ D.centerValue = P.base ∧
    L.SideTree bg J D le_rfl := by
  obtain ⟨D,hd,hs⟩ := P.checked_side (Fin.le_last P.r)
  have hc := hd.center rfl
  refine ⟨D,⟨⟨hd.legal,P.safe.mono fun _ h => hd.fits _ h⟩,hc.clean,P.safe.mono (fun _ h => hc.concentrates _ h),
    P.safe.mono (fun _ h => hd.joint _ h),?_⟩,hd.eq,hc.center,hs⟩
  rw [hd.eq]
  exact P.safe.mono fun _ h => P.outer h

end Model
end Hilbert16.Flags.Layout



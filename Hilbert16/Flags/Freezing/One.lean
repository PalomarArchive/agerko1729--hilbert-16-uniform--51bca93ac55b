module

public import Hilbert16.Flags.Freezing.Endpoint
public import Hilbert16.Flags.Freezing.Generated
public import Hilbert16.Transfer.Freeze.One

@[expose] public section

/-! A single one-rate tree witnesses the finite transitions,
side bounds and frozen jet estimates simultaneously. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}

open Generated
namespace Model
variable [IsScalarTower ℝ ℂ Y] [l.NeBot] (P : L.Model bg J)

lemma freezing_coefficient (hs : ∀ A ≥ M,P.Safe A) (v k : ℕ) :
    L.FreezingOnTree M bg J (P.coefficient v k) (L.child P.r).isLt :=
  FreezingOnTree.generated (hs M le_rfl).1 _ _ (fun A hA => (hs A hA).2.2.2) fun _ hy u =>
    analytic_rowFn _ _ _ P.rate (P.affine _ hy) (fun i => P.background i _ hy)
      (P.analytic _ _ (Nat.le_of_lt_succ u.isLt) _ _ hy)

lemma freezing_released (hJ : IsOpen J) (hs : ∀ A ≥ M,P.Safe A) (v : ℕ) :
    L.FreezingOnTree M bg J (P.released v) (L.child P.r).isLt :=
  FreezingOnTree.collect (P.locally_finite v) (P.freezing_row hJ hs le_rfl (L.child_lt P.dep) v)
    (fun k t => (P.freezing_coefficient hs v k).2 t)

def BuildsFreezing (M : ℝ) (v : ℕ) (i : Fin (n+1)) (F : Point n Y → ℂ) : Prop :=
  ∃ D : Tree n Y (i.val+1), P.Checked v F D i.isLt ∧ L.SideTree bg J D i.isLt ∧ L.FreezingOnTree M bg J D i.isLt

omit [IsScalarTower ℝ ℂ Y] [l.NeBot] in
lemma lower_freezing {v F} (hi : i ≠ 0) (hc : P.BuildsFreezing M v (prev i) F) :
    ∃ D : Tree n Y i.val, P.Checked v F D i.isLt.le ∧ L.SideTree bg J D i.isLt.le ∧ L.FreezingOnTree M bg J D i.isLt.le := by
  have ht : (prev i).val+1 = i.val := by have h : i.val ≠ 0 := fun h => hi (Fin.ext h); unfold prev; simp only; omega
  have h : ∀ q (hq : q ≤ n+1), (prev i).val+1 = q → ∃ D : Tree n Y q, P.Checked v F D hq ∧ L.SideTree bg J D hq ∧ L.FreezingOnTree M bg J D hq := by
    rintro q hq rfl
    exact hc
  exact h _ _ ht

variable (hJ : IsOpen J) (ht : ∀ A ≥ M,P.Safe A)
include hJ ht

lemma checked_freezing_row (v : ℕ) (hi : L.child P.r ≤ i) (hr : i < P.r) : P.BuildsFreezing M v i (P.row i v) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨_,P.checked_released v,P.side_released v,P.freezing_released hJ ht v⟩
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have hp := prev_lt hz
    obtain ⟨D,hd,hs,hf⟩ := P.lower_freezing hz (ih _ hp (le_prev hi) (hp.trans hr))
    exact ⟨_,P.checked_row_nodes v hi hr D hd,SideTree.index _ (fun _ hk _ => (P.side_peel hr hi v D hd.eq).mono hk)
      (fun _ => hs),FreezingOnTree.index _ (P.freezing_row hJ ht hi.le hr v) (fun _ => hf)⟩

lemma checked_freezing (hi : P.r ≤ i) : P.BuildsFreezing M 0 i P.value := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · have hl := L.child_lt P.dep
      have hz := ((Fin.zero_le _).trans_lt hl).ne'
      choose D hd hs hf using (fun v => P.lower_freezing hz (P.checked_freezing_row hJ ht v (le_prev hl) (prev_lt hz)))
      exact ⟨_,P.checked_rate_nodes D hd,
        SideTree.index _ (fun K hk hc => (P.restrict hk).side_actions hc D (fun v => (hd v).eq)) hs,
        FreezingOnTree.index _ (P.freezing_value hJ ht le_rfl) hf⟩
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    obtain ⟨D,hd,hs,hf⟩ := P.lower_freezing hz (ih _ (prev_lt hz) (le_prev hi))
    exact ⟨_,P.checked_above_nodes hi D hd,
      SideTree.index _ (fun _ hk _ => (SideFit.single_zero D hd.eq (P.side_value hi.le)).mono hk) (fun _ => hs),
      FreezingOnTree.index _ (P.freezing_value hJ ht hi.le) (fun _ => hf)⟩

theorem freezing_family : ∃ D, L.Family bg J D ∧ D.root = P.value ∧ D.centerValue = P.base ∧
    L.SideTree bg J D le_rfl ∧ L.FreezingOnTree M bg J D le_rfl := by
  obtain ⟨D,hd,hs,hf⟩ := P.checked_freezing hJ ht (Fin.le_last P.r)
  have hc := hd.center rfl
  refine ⟨D,⟨⟨hd.legal,P.safe.mono fun _ h => hd.fits _ h⟩,hc.clean,P.safe.mono (fun _ h => hc.concentrates _ h),
    P.safe.mono (fun _ h => hd.joint _ h),?_⟩,hd.eq,hc.center,hs,hf⟩
  rw [hd.eq]
  exact P.safe.mono fun _ h => P.outer h

end Model
end Hilbert16.Flags.Layout

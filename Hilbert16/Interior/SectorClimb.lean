module

public import Hilbert16.Interior.SectorJoin

@[expose] public section

/-! # Repeating unchanged rows above the scale of their first expansion -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
variable {r i : Fin (n+1)} (P : L.Canvas bg J)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Moving
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {q : ℕ} {hq : q ≤ n+1}
  {W Z : Point n Y → ℂ} {D E : Tree n Y q} {g : Y → ℂ}
  {o : Prop} {s : ℝ}


variable {P}
omit [IsScalarTower ℝ ℂ Y] in
lemma climb (h : P.Supports W i.isLt o g) (hr : i ≤ r)
    (hv : ∀ j,i < j → j ≤ r → P.Valid j W)
    (hf : ∀ j,i < j → j ≤ r → P.Frozen j W) (hc : ∀ j,i < j → j ≤ r → o → P.Converges j W g) :
    P.Supports W r.isLt o g := by
  have step (k : ℕ) : ∀ j : Fin (n+1),j.val = k → i ≤ j → j ≤ r → P.Supports W j.isLt o g := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj h₁ h₂
      rcases h₁.eq_or_lt with rfl|h₁
      · exact h
      have he : j ≠ 0 := ((Fin.zero_le _).trans_lt h₁).ne'
      have hp : prev j < j := prev_lt he
      refine supports_lift (hv j h₁ h₂) (hf j h₁ h₂) (hc j h₁ h₂) ?_
      exact (ih _ (hj ▸ (show (prev j).val < j.val from hp)) (prev j) rfl (le_prev h₁) (hp.le.trans h₂)).lower he
  exact step r.val r rfl hr le_rfl

omit [IsScalarTower ℝ ℂ Y] in
theorem supports_outer (h : P.Supports W (Fin.last n).isLt True g) (hv : P.Valid (Fin.last n) W)
    (hf : P.Frozen (Fin.last n) W) (ha : ∀ A, P.SafeBook A → L.OuterAll A bg J W) :
    ∃ D : Tree n Y (n+1), D.root = W ∧ D.centerValue = g ∧ L.Family bg J D ∧ L.SideTree bg J D le_rfl ∧
      ∃ M,L.FreezingOnTree M bg J D le_rfl := by
  obtain ⟨D,hD,hc⟩ := h
  have he := hc trivial
  let E := Tree.step W D.support D.next
  have hu : L.SideTree bg J E le_rfl := by
    refine ⟨fun K hk hc => SideFit.make fun d => ?_,hD.side.2⟩
    refine ((hD.side.1 K hk hc).transition d).mono ?_
    filter_upwards [L.side_proper bg K (Fin.last n)] with x hx
    change ‖W x - _‖ ≤ ‖D.root x - _‖
    rw [hD.value hx]
    exact le_rfl
  have hl : E.Legal J := hD.legal.unroll
  obtain ⟨M,hM⟩ := eventually_atTop.mp P.safeBook
  refine ⟨E,rfl,he.eq,⟨⟨hl,?_⟩,he.clean,?_,?_,P.safeBook.mono ha⟩,hu,M,hf M hM,(hD.freezing M hM).2⟩
  · filter_upwards [P.safeBook] with A hs β m _ B U p T ord K hi
    have hf := (hD.fits A hs T hi).unroll
    refine ⟨(hv T hi hs).1,hf.2.1,fun d ε hε => (hf.2.2 d ε hε).mono ?_⟩
    filter_upwards [(hD.eval_eq hi).filter_mono ((T.collar_zone _ 0 hε).trans (T.zone_le (Fin.zero_le _) 0))] with x hx
    change ‖T.eval ord W x - _‖ ≤ ‖T.eval ord D.root x - _‖
    rw [hx]
  · filter_upwards [P.safeBook] with A hs β m _ B U p T ord K hi
    have hf := he.limit A hs T hi
    refine ⟨?_,hf.2⟩
    intro k hk y hy ho
    exact (hf.1 hk y hy ho).congr' ((hD.eval_eq hi).filter_mono
      (hk.trans ((T.annulus_zone _ _).trans (T.zone_le (Fin.zero_le _) 0))))
  filter_upwards [P.safeBook] with A hs β m _ B U p T ord K hi
  exact ⟨(hv T hi hs).2.1,(hD.joint A hs T hi).2⟩

end Canvas
end Hilbert16.Flags.Layout

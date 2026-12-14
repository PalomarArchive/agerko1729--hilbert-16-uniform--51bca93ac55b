module

public import Hilbert16.Flags.SideCollect

@[expose] public section

/-! Splitting off the actual leading child at the moving side. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  {i : Fin (n+1)} {h : q+1 ≤ n+1} {D : Tree n Y (q+1)} {E : Tree n Y q}

lemma SideFit.lift (he : Expansion.Subexponential (L.sideFilter bg J (top h)) (height (top h)) E.root) :
    L.SideFit bg J E.lift (top h) := by
  refine make fun d => ?_
  have heq : sideTail (top h) E.lift d =ᶠ[L.sideFilter bg J (top h)] if 0 ≤ d then 0 else E.root := by
    refine ⟨0,?_⟩
    filter_upwards [] with A β m _ B U p T ord K hi
    have hh := T.sideTail_eq L (D := E.lift) ord h d
    rw [Moving.sideError,T.partial_lift] at hh
    refine .of_forall fun x => ?_
    split
    · rename_i h'
      rw [ite_eq_left h',show E.lift.root=E.root from rfl,sub_self] at hh
      exact congrFun hh x
    rename_i h'
    rw [ite_eq_right h',sub_zero] at hh
    exact congrFun hh x
  have ht : Expansion.Estimate (L.sideFilter bg J (top h)) (height (top h)) (if 0 ≤ d then 0 else E.root) d := by
    split
    · exact ⟨0,.of_forall fun _ => by simp [Real.exp_nonneg]⟩
    exact .of_subexponential he (lt_of_not_ge ‹_›)
  exact ht.mono (heq.mono fun _ e => (congrArg norm e).le)

lemma SideFit.center (hd : L.SideFit bg J D i) (hl : D.Legal J) :
    Expansion.Subexponential (L.sideFilter bg J i) (height i) (D.next 0).root := by
  intro c hc
  by_cases h : 0 ∈ D.support.set
  · have he : sidePiece i D 0 = (D.next 0).root := by ext w; simp [sidePiece,Expansion.weight]
    rw [← he]
    exact hd.order 0 h (-c) (neg_lt_zero.mpr hc)
  rw [hl.unroll.1 0 h,Tree.zero_root]
  exact ⟨0,.of_forall fun _ => by simp [Real.exp_nonneg]⟩

lemma SideFit.increment (hd : L.SideFit bg J D (top h)) (hl : D.Legal J) :
    L.SideFit bg J D.increment (top h) := by
  refine make fun d => ?_
  have ht := (hd.transition d).sub ((SideFit.lift (hd.center hl)).transition d)
  apply ht.mono
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  have he : T.eval ord (sideTail (top h) D.increment d) =
      T.eval ord (sideTail (top h) D d) - T.eval ord (sideTail (top h) (D.next 0).lift d) := by
    simp only [T.sideTail_eq,Moving.sideError,T.partial_increment hl]
    change T.eval ord D.root - T.eval ord (D.next 0).root - _ = T.eval ord D.root - _ - (T.eval ord (D.next 0).root - _)
    abel
  exact .of_forall fun x => (congrArg norm (congrFun he x)).le

lemma SideFit.gap (hd : L.SideFit bg J D i) {a b : ℝ} (ha : a ∈ lowerBounds D.support.set) (hb : b < a) :
    Expansion.Estimate (L.sideFilter bg J i) (height i) D.root b := by
  have he : D.support.cut b = ∅ := by
    ext t
    simp only [Support.mem_cut,Finset.notMem_empty,iff_false]
    exact fun h => hb.not_ge ((ha h.1).trans h.2)
  simpa only [he,Finset.sum_empty,sub_zero] using hd.transition b

lemma SideTree.lift (hd : L.SideTree bg J E ((Nat.le_succ _).trans h))
    (he : ∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K (top h)) (height (top h)) E.root) :
    L.SideTree bg J E.lift h := by
  refine ⟨fun K hk hc => SideFit.lift (he K hk hc),fun t => ?_⟩
  simp only [Tree.lift,Tree.next]
  split <;> first | exact hd | exact SideTree.zero _ _ _ _

lemma SideTree.increment (hd : L.SideTree bg J D h) (hl : D.Legal J) :
    L.SideTree bg J D.increment h := by
  refine ⟨fun K hk hc => (hd.1 K hk hc).increment (hl.restrict hk),fun t => ?_⟩
  simp only [Tree.increment,Tree.next]
  split <;> first | exact hd.2 t | exact SideTree.zero _ _ _ _

lemma SideTree.mixed {I : Type} {D : I → Tree n Y (q+1)}
    (hd : ∀ j, L.SideTree bg J (D j) h) (hl : ∀ j, (D j).Legal J)
    (he : L.SideTree bg J E ((Nat.le_succ _).trans h)) (hv : E.Legal J)
    (hb : ∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K (top h)) (height (top h)) E.root)
    (w : List I) : L.SideTree bg J (Tree.mixed D E w) h := by
  induction w with
  | nil => exact he.lift hb
  | cons i w ih => exact ((hd i).increment (hl i)).product ih (hl i).increment (Tree.legal_mixed _ hl hv w)

end Hilbert16.Flags.Layout



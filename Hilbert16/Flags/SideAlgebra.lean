module

public import Hilbert16.Flags.SideFit

@[expose] public section

/-! Finite transitions are stable under arithmetic, including at the side. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Support

lemma left_gap (S : Support) {t b : ℝ} (ht : t ∈ S.set) (hb : b < t) :
    ∃ c ∈ Ioo b t, S.cut t = insert t (S.cut c) := by
  have hu : ∀ᶠ c in 𝓝[<] t, ∀ u ∈ S.cut t, u < t → u < c := by
    refine (eventually_all_finset _).mpr fun u _ => ?_
    by_cases h : u < t
    · exact ((eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    exact Eventually.of_forall fun _ ht => (h ht).elim
  have hh : ∀ᶠ c in 𝓝[<] t, b < c ∧ c < t :=
    ((eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨c,hu,hc⟩ := (hu.and hh).exists
  refine ⟨c,hc,?_⟩
  ext u
  simp only [Finset.mem_insert,mem_cut]
  refine ⟨fun h => ?_,fun h => h.elim (fun e => e.symm ▸ ⟨ht,le_rfl⟩) (fun h => ⟨h.1,h.2.trans hc.2.le⟩)⟩
  rcases h.2.eq_or_lt with he|he
  · exact .inl he
  exact .inr ⟨h.1,(hu _ (mem_cut.mpr h) he).le⟩

lemma Transitions.orders {X : Type*} {l : Filter X} {V : X → ℝ} {F : X → ℂ}
    {S : Support} {P : ℝ → X → ℂ} (h : Transitions l V F S P) (hv : ∀ᶠ x in l, 0 ≤ V x) :
    Orders l V S P := by
  intro t ht b hb
  obtain ⟨c,hc,he⟩ := S.left_gap ht hb
  have hn : t ∉ S.cut c := fun h => hc.2.not_ge (mem_cut.mp h).2
  have hz := ((h c).weaken hv hc.1.le).add ((h t).weaken hv hb.le).neg
  rw [he,Finset.sum_insert hn,show F - ∑ u ∈ S.cut c, P u + -(F - (P t + ∑ u ∈ S.cut c,P u)) = P t by abel] at hz
  exact hz

end Hilbert16.Transfer.Support

namespace Hilbert16.Flags.Layout
open Expansion Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {D E : Tree n Y (q+1)} {i : Fin (n+1)}

lemma side_product_partial (d : ℝ) :
    (∑ t ∈ (D.product E).support.cut d, sidePiece i (D.product E) t) =
      ∑ a ∈ D.support.below E.support d, sidePiece i D a.1 * sidePiece i E a.2 := by
  rw [Support.below,Finset.sum_biUnion (D.support.disjoint E.support d)]
  refine Finset.sum_congr rfl fun t _ => ?_
  change weight (coord i) (-t) *
    (Tree.sum (D.support.pairs E.support t) fun u => (D.next u.1).product (E.next u.2)).root = _
  rw [Tree.sum_root,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he := ((D.support.mem_pairs E.support).mp ha).2.2
  rw [Tree.product_root,← he,neg_add,← weight_mul]
  exact mul_mul_mul_comm _ _ _ _

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
namespace SideFit
lemma make (h : ∀ d, Expansion.Estimate (L.sideFilter bg J i) (height i) (sideTail i D d) d) :
    L.SideFit bg J D i :=
  ⟨h,Support.Transitions.orders h ((L.side_large bg J i le_rfl).eventually_ge_atTop 0)⟩

lemma mono {U : Set Y} (h : L.SideFit bg J D i) (hu : U ⊆ J) : L.SideFit bg U D i := by
  refine make fun d => ?_
  obtain ⟨C,hC⟩ := h.transition d
  exact ⟨C,hC.filter_mono (L.side_mono bg J i hu)⟩

theorem product (h : L.SideFit bg J D i) (k : L.SideFit bg J E i) : L.SideFit bg J (D.product E) i := by
  refine make fun d => ?_
  rw [sideTail,side_product_partial,Tree.product_root]
  exact h.transition.product k.transition h.order k.order ((L.side_large bg J i le_rfl).eventually_ge_atTop 0) d

theorem sum {I : Type*} (s : Finset I) {D : I → Tree n Y (q+1)}
    (hl : ∀ t ∈ s, (D t).Legal J) (h : ∀ t ∈ s, L.SideFit bg J (D t) i) :
    L.SideFit bg J (Tree.sum s D) i := by
  refine make fun d => ?_
  have he : sideTail i (Tree.sum s D) d = ∑ t ∈ s, sideTail i (D t) d := by
    unfold sideTail
    rw [Tree.sum_root,Finset.sum_sub_distrib]
    congr 1
    have hx (x : ℝ) : sidePiece i (Tree.sum s D) x = ∑ t ∈ s,sidePiece i (D t) x := by
      change weight (coord i) (-x) * (Tree.sum s fun t => (D t).next x).root = _
      rw [Tree.sum_root,Finset.mul_sum]
      rfl
    simp_rw [hx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    symm
    refine Finset.sum_subset (Support.cut_subset s (fun t => (D t).support) ht d) fun x hx he => ?_
    have hu : x ∉ (D t).support.set := fun hu => he (Support.mem_cut.mpr ⟨hu,(Support.mem_cut.mp hx).2⟩)
    rw [sidePiece,(hl t ht).unroll.1 _ hu,Tree.zero_root,mul_zero]
  rw [he]
  exact Expansion.Estimate.sum fun t ht => (h t ht).transition d

theorem plus (h : L.SideFit bg J D i) (k : L.SideFit bg J E i) (hd : D.Legal J) (he : E.Legal J) :
    L.SideFit bg J (D.plus E) i := by
  unfold Tree.plus
  apply sum <;> intro t _ <;> cases t <;> assumption

end SideFit
end Hilbert16.Flags.Layout


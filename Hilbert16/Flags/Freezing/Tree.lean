module

public import Hilbert16.Flags.Freezing.Polynomial

@[expose] public section

/-! Coefficient-wise bounds with the same band threshold at every depth. -/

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
namespace FreezingOnTree
variable {D E : Tree n Y q} {h : q ≤ n+1}

lemma zero (h : q ≤ n+1) : L.FreezingOnTree M bg J 0 h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨FreezingOn.zero,fun _ => ih _⟩

lemma index {I : Type} (Q : Index I) {D : I → Tree n Y q} {h : q+1 ≤ n+1}
    (ht : L.FreezingOn M bg J (top h) F)
    (hd : ∀ t,L.FreezingOnTree M bg J (D t) ((Nat.le_succ _).trans h)) :
    L.FreezingOnTree M bg J (Q.node D F) h := by
  refine ⟨ht,fun t => ?_⟩
  change L.FreezingOnTree M bg J (Q.next D t) _
  unfold Index.next
  split
  · exact hd _
  exact zero _

theorem sum {I : Type} (s : Finset I) {D : I → Tree n Y q}
    (hd : ∀ t ∈ s,L.FreezingOnTree M bg J (D t) h) : L.FreezingOnTree M bg J (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨FreezingOn.sum s (fun t ht => (hd t ht).1),fun t => ih (fun u hu => (hd u hu).2 t)⟩

theorem product (hd : L.FreezingOnTree M bg J D h) (he : L.FreezingOnTree M bg J E h) :
    L.FreezingOnTree M bg J (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨hd.1.mul he.1,fun _ => sum _ (fun u _ => ih (hd.2 _) (he.2 _))⟩

theorem plus (hd : L.FreezingOnTree M bg J D h) (he : L.FreezingOnTree M bg J E h) :
    L.FreezingOnTree M bg J (D.plus E) h := by
  unfold Tree.plus
  apply sum
  intro t _
  cases t <;> assumption

theorem collect {I : Type} {D : I → Tree n Y (q+1)} {h : q+1 ≤ n+1} (Q : Tree.Local D)
    (ht : L.FreezingOn M bg J (top h) F)
    (hd : ∀ a t,L.FreezingOnTree M bg J ((D a).next t) ((Nat.le_succ _).trans h)) :
    L.FreezingOnTree M bg J (Q.collect F) h :=
  ⟨ht,fun t => sum _ (fun a _ => hd a t)⟩

lemma mixed_children {I : Type} {D : I → Tree n Y (q+1)} {h : q+1 ≤ n+1}
    (hd : ∀ j,L.FreezingOnTree M bg J (D j) h)
    (he : L.FreezingOnTree M bg J E ((Nat.le_succ _).trans h)) (w : List I) (t : ℝ) :
    L.FreezingOnTree M bg J ((Tree.mixed D E w).next t) ((Nat.le_succ _).trans h) := by
  induction w generalizing t with
  | nil =>
    simp only [Tree.mixed,Tree.lift,Tree.next]
    split <;> first | exact he | exact zero _
  | cons j w ih =>
    have ht (v) : L.FreezingOnTree M bg J ((D j).increment.next v) ((Nat.le_succ _).trans h) := by
      simp only [Tree.increment,Tree.next]
      split <;> first | exact (hd j).2 _ | exact zero _
    exact sum _ (fun a _ => (ht _).product (ih _))

end FreezingOnTree
end Hilbert16.Flags.Layout

module

public import Hilbert16.Flags.SideModel

@[expose] public section

/-! Side estimates at every node of a finite-depth coefficient tree.
The bounded ordinary set may be chosen after the node. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] (bg : Fin (n+1) → Y → ℂ) (J : Set Y)

def SideTree : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∀ K ⊆ J, IsCompact K → L.SideFit bg K D (top h)) ∧
    ∀ t, SideTree (D.next t) ((Nat.le_succ _).trans h)

namespace SideTree
lemma zero (h : q ≤ n+1) : L.SideTree bg J 0 h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K _ _ => SideFit.make fun d => ?_,fun _ => ih _⟩
    change Expansion.Estimate _ _ (0 - ∑ t ∈ (0:Support).cut d, _) _
    rw [Support.zero_cut,Finset.sum_empty,sub_zero]
    exact ⟨0,.of_forall fun _ => by simpa using (Real.exp_pos _).le⟩

lemma atom (h : q ≤ n+1) (e : Exponent q) {g : Y → ℂ} (hg : ContinuousOn g J) :
    L.SideTree bg J (Tree.atom h e g) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk _ => SideFit.atom _ _ _ _ (hg.mono hk),fun t => ?_⟩
    rw [Tree.atom_next]
    split
    · exact ih _ _
    exact zero _ _ _ _

variable {L bg J} {D E : Tree n Y q} {h : q ≤ n+1}

lemma mono (hd : L.SideTree bg J D h) {K : Set Y} (hk : K ⊆ J) : L.SideTree bg K D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨fun U hu hc => hd.1 U (hu.trans hk) hc,fun t => ih (hd.2 t)⟩

lemma index {I : Type} (Q : Index I) {F : Point n Y → ℂ} {D : I → Tree n Y q} {h : q+1 ≤ n+1}
    (ht : ∀ K ⊆ J, IsCompact K → L.SideFit bg K (Q.node D F) (top h))
    (hd : ∀ t, L.SideTree bg J (D t) ((Nat.le_succ _).trans h)) : L.SideTree bg J (Q.node D F) h := by
  refine ⟨ht,fun t => ?_⟩
  change L.SideTree bg J (Q.next D t) _
  unfold Index.next
  split
  · exact hd _
  exact zero _ _ _ _

theorem sum {I : Type*} (s : Finset I) {D : I → Tree n Y q}
    (hl : ∀ t ∈ s, (D t).Legal J) (hd : ∀ t ∈ s, L.SideTree bg J (D t) h) :
    L.SideTree bg J (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hc => SideFit.sum _ (fun t ht => (hl t ht).restrict hk)
      (fun t ht => (hd t ht).1 K hk hc),fun t => ?_⟩
    exact ih (fun u hu => (hl u hu).unroll.2 t) (fun u hu => (hd u hu).2 t)

theorem product (hd : L.SideTree bg J D h) (he : L.SideTree bg J E h) (hv : D.Legal J) (hw : E.Legal J) :
    L.SideTree bg J (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hc => (hd.1 K hk hc).product (he.1 K hk hc),fun t => ?_⟩
    exact sum _ (fun u _ => (hv.unroll.2 _).product (hw.unroll.2 _))
      (fun u _ => ih (hd.2 _) (he.2 _) (hv.unroll.2 _) (hw.unroll.2 _))

theorem plus (hd : L.SideTree bg J D h) (he : L.SideTree bg J E h) (hv : D.Legal J) (hw : E.Legal J) :
    L.SideTree bg J (D.plus E) h := by
  unfold Tree.plus
  apply sum <;> intro t _ <;> cases t <;> assumption

end SideTree
end Hilbert16.Flags.Layout




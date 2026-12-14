module

public import Hilbert16.Flags.Freezing.Tests

@[expose] public section

/-! A single threshold for the whole coefficient tree. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Generated Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) (M : ℝ) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
  (F : Point n Y → ℂ) (S : RowFormula n Y)

def FreezingOn := ∃ S : RowFormula n Y,S.Stationary ∧ ∀ A ≥ M,L.FreezingTest bg J i F S A

def FreezingOnTree : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => L.FreezingOn M bg J (top h) D.root ∧ ∀ t,FreezingOnTree (D.next t) ((Nat.le_succ _).trans h)

variable {L M bg J i F S} {K : Set Y} {D : Tree n Y q} {h : q ≤ n+1}

lemma FreezingOn.restrict (h : L.FreezingOn M bg J i F) (hk : K ⊆ J) : L.FreezingOn M bg K i F := by
  obtain ⟨S,hs,he⟩ := h
  refine ⟨S,hs,?_⟩
  intro A hA β m _ B U p T ord W hx
  exact he A hA T ⟨hx.subset.trans hk,hx.band,hx.background,hx.control⟩

lemma FreezingOnTree.restrict (hf : L.FreezingOnTree M bg J D h) (hk : K ⊆ J) : L.FreezingOnTree M bg K D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.restrict hk,fun t => ih (hf.2 t)⟩

lemma FreezingOnTree.row (hf : L.FreezingOnTree M bg J D h) (v : List ℝ) (hv : v.length+i.val+1=q) :
    L.FreezingOn M bg J i (D.rows v) := by
  induction v generalizing q with
  | nil =>
    cases q with
    | zero => omega
    | succ q =>
      have he : i = top h := Fin.ext (by simpa [top] using hv)
      subst i
      simpa only [Tree.rows] using hf.1
  | cons a v ih =>
    cases D with
    | pair => omega
    | step => exact ih (hf.2 a) (by simp only [List.length_cons] at hv; omega)

lemma FreezingOn.larger (h : L.FreezingOn M bg J i F) {N : ℝ} (hm : M ≤ N) :
    L.FreezingOn N bg J i F := by
  obtain ⟨S,hs,he⟩ := h
  exact ⟨S,hs,fun A ha => he A (hm.trans ha)⟩

lemma FreezingOnTree.larger (hf : L.FreezingOnTree M bg J D h) {N : ℝ} (hm : M ≤ N) :
    L.FreezingOnTree N bg J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.larger hm,fun t => ih (hf.2 t)⟩

lemma FreezingOn.eventual (h : L.FreezingOn M bg J i F) : L.Freezing bg J i F := by
  obtain ⟨S,hs,he⟩ := h
  exact ⟨S,hs,(eventually_ge_atTop M).mono he⟩

lemma FreezingOnTree.eventual (hf : L.FreezingOnTree M bg J D h) : L.FreezingTree bg J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.eventual,fun t => ih (hf.2 t)⟩

end Hilbert16.Flags.Layout

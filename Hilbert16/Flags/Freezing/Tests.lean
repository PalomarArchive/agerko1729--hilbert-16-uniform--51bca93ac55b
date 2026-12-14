module

public import Hilbert16.Flags.FrozenAt
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

/-! Certification of frozen formulas on moving active zones.
The gate values are determined by the scales alone, allowing
the ordinary arguments to vary independently. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Generated Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
  (F : Point n Y → ℂ) (S : RowFormula n Y)

def RowFormula.Stationary := ∀ z y,S.frozen (z,y) = S.frozen (z,0)

def FreezingTest (A : ℝ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ N, ∃ r > 0, ∃ C, ∀ᶠ x in T.points 0 (T.active i e),
      L.FrozenAt bg i F S N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x)

def Freezing := ∃ S : RowFormula n Y,S.Stationary ∧ ∀ᶠ A in atTop,L.FreezingTest bg J i F S A

def FreezingTree : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => L.Freezing bg J (top h) D.root ∧ ∀ t,FreezingTree (D.next t) ((Nat.le_succ _).trans h)

variable {L bg J i F S} {K : Set Y} {D : Tree n Y q} {h : q ≤ n+1}

lemma Freezing.restrict (h : L.Freezing bg J i F) (hk : K ⊆ J) : L.Freezing bg K i F := by
  obtain ⟨S,hs,he⟩ := h
  refine ⟨S,hs,?_⟩
  filter_upwards [he] with A he β m _ B U p T ord W hx
  exact he T ⟨hx.subset.trans hk,hx.band,hx.background,hx.control⟩

lemma FreezingTree.restrict (hf : L.FreezingTree bg J D h) (hk : K ⊆ J) : L.FreezingTree bg K D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.restrict hk,fun t => ih (hf.2 t)⟩

lemma FreezingTree.row (hf : L.FreezingTree bg J D h) (v : List ℝ) (hv : v.length+i.val+1=q) :
    L.Freezing bg J i (D.rows v) := by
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

end Hilbert16.Flags.Layout

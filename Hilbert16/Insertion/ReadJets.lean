module

public import Hilbert16.Insertion.ReadElementary

@[expose] public section

/-! Test arbitrary independent jets of products of transfer functions. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {R : Rings}

variable {a b : Atom}

theorem Atom.Channels.prod (ha : a.Channels R) (hb : b.Channels R) : (a.prod b).Channels R := by
  intro n z C q hi l
  let A := ContinuousLinearMap.fst ℝ a.A.X b.A.X
  let B := ContinuousLinearMap.snd ℝ a.A.X b.A.X
  let P := ContinuousLinearMap.fst ℝ a.B.X b.B.X
  let Q := ContinuousLinearMap.snd ℝ a.B.X b.B.X
  have h₁ := ha C (A.comp q) (hi.mono fun _ h => h.1) (l.map A)
  have h₂ := hb C (B.comp q) (hi.mono fun _ h => h.2) (l.map B)
  refine (h₁.prod h₂).congr ?_
  filter_upwards [inside C q hi] with w hw
  let x := q (C.back w)
  have hx := (a.prod b).analytic x hw
  apply Prod.ext
  · exact (directions_pull A l (x := x) (a.analytic _ hw.1)).symm.trans (directions_linear P l hx)
  exact (directions_pull B l (x := x) (b.analytic _ hw.2)).symm.trans (directions_linear Q l hx)

theorem Allowed.channels {T : Set Atom} (h : Allowed T a) (ht : ∀ b ∈ T, b.Channels R) : a.Channels R := by
  induction h with
  | compact h => exact Atom.compact_channels h
  | exp => exact Atom.exponential_channels
  | transfer h => exact ht _ h
  | prod _ _ h k => exact h.prod k

variable {q : (Fin n → ℝ) →L[ℝ] a.A.X} (h : a.Channels R) (hi : ∀ᶠ i in atTop, q (z (C.σ i)) ∈ a.box)
include h hi

theorem Atom.Channels.jet {f : a.A.X → X} (hf : Jet a.f f) (l : List a.A.X) :
    Reads C (directions f l ∘ q ∘ C.back) R := by
  induction hf generalizing l with
  | base => exact h C q hi l
  | next hf ih =>
    refine Reads.clm fun v => (ih (l ++ [v])).congr ?_
    exact (inside C q hi).mono fun w hw => (directions_next l v (hf.analytic a.analytic _ hw)).symm

theorem Atom.Channels.poly {f : (Fin n → ℝ) → X} (hf : JetPoly a.f q f) : Reads C (f ∘ C.back) R := by
  induction hf with
  | leaf hj => exact h.jet hi hj []
  | const c => exact Reads.const c
  | var => exact back_reads C
  | add _ _ ha hb => exact ha.add hb
  | linear u _ ha => exact ha.linear u
  | bilin u _ _ ha hb => exact ha.bilin hb u

end Hilbert16.Interior.Bridge

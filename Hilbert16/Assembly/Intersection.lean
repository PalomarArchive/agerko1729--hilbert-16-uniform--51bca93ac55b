module

public import Hilbert16.Margins

@[expose] public section

/-! # Simultaneous margins for finitely many admissible domains (§13.6) -/

open Set Filter Function
open scoped Topology

namespace Hilbert16.Domain

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι]

def whole : Domain E where
  U := univ
  isOpen := isOpen_univ
  size := 0
  g := Fin.elim0
  positive i := Fin.elim0 i
  analytic i := Fin.elim0 i
  complete := by simp

def all (D : ι → Domain E) : Domain E := by
  classical
  let B := Σ i, Fin (D i).size
  let k := (Fintype.equivFin B).symm
  let g := fun j => (D (k j).fst).g (k j).snd
  refine ⟨⋂ i, (D i).U, isOpen_iInter_of_finite fun i => (D i).isOpen,
    Fintype.card B,g,fun j x hx => (D _).positive _ x (mem_iInter.mp hx _),
    fun j x hx => (D _).analytic _ x (mem_iInter.mp hx _),?_⟩
  intro δ hδ
  have h : {x | x ∈ ⋂ i, (D i).U ∧ ∀ j, δ ≤ g j x} =
      ⋂ i, {x | x ∈ (D i).U ∧ ∀ j, δ ≤ (D i).g j x} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · rintro ⟨hx,hg⟩ i
      refine ⟨hx i,fun j => ?_⟩
      obtain ⟨l,hl⟩ := k.surjective ⟨i,j⟩
      have hv := hg l
      unfold g at hv
      rw [hl] at hv
      exact hv
    intro hx
    exact ⟨fun i => (hx i).1,fun j => (hx _).2 _⟩
  rw [h]
  exact isClosed_iInter fun i => (D i).complete δ hδ

theorem mem_all (D : ι → Domain E) (x : E) : x ∈ (all D).U ↔ ∀ i, x ∈ (D i).U :=
  mem_iInter

end
end Hilbert16.Domain

module

public import Hilbert16.Interior.KnownLabels

@[expose] public section

/-! # Disjoint cells from ordered physical tests -/

noncomputable section
open Set Filter
namespace Hilbert16.Projection

variable {α ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {s : α → Set E} {p q : α → E → Prop}

omit [FiniteDimensional ℝ E] in
theorem Decision.nest (h : Decision s p) (g : Decision (whereAt s p) q) :
    Decision s (fun a x => p a x ∧ q a x) := by
  constructor
  · convert g.yes using 1
    ext a x
    exact and_assoc.symm
  convert h.no.union g.no using 1
  ext a x
  simp only [whereAt,mem_ofPred_eq,mem_union]
  tauto

theorem Known.interval {f : α → E → ℝ} (h : Known s f) (I : α → Set ℝ)
    (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected) :
    Decision s (fun a x => f a x ∈ I a) := by
  have hs := h.domain
  have he := Decision.parameter hs (fun a => (I a).Nonempty)
  have h₁ := (Decision.parameter hs (fun a => ¬ BddBelow (I a))).or
    ((Known.parameter hs (fun a => sInf (I a))).lt h)
  have h₂ := (Decision.parameter hs (fun a => ¬ BddAbove (I a))).or
    (h.lt (Known.parameter hs (fun a => sSup (I a))))
  refine (he.and (h₁.and h₂)).congr fun a x _ => ?_
  constructor
  · rintro ⟨he,hl,hu⟩
    have hv : ∃ y ∈ I a, y < f a x := by
      by_contra! hn
      exact hl.elim (fun h => h ⟨_,hn⟩) (fun h => h.not_ge (le_csInf he hn))
    have hw : ∃ z ∈ I a, f a x < z := by
      by_contra! hn
      exact hu.elim (fun h => h ⟨_,hn⟩) (fun h => h.not_ge (csSup_le he hn))
    obtain ⟨y,hy,hl⟩ := hv
    obtain ⟨z,hz,hu⟩ := hw
    exact (hi a).out hy hz ⟨hl.le,hu.le⟩
  intro hv
  obtain ⟨l,u,⟨hl,hu⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((ho a).mem_nhds hv)
  obtain ⟨z,hz,hz'⟩ := exists_between hl
  obtain ⟨w,hw,hw'⟩ := exists_between hu
  refine ⟨⟨_,hv⟩,?_,?_⟩
  · by_cases he : BddBelow (I a)
    · exact Or.inr ((csInf_le he (hi ⟨hz,hz'.trans hu⟩)).trans_lt hz')
    exact Or.inl he
  by_cases he : BddAbove (I a)
  · exact Or.inr (hw.trans_le (le_csSup he (hi ⟨hl.trans hw,hw'⟩)))
  exact Or.inl he

namespace Selection
variable (t : ι → α → E → Prop)

def first (i : Option ι) (a : α) (x : E) : Prop :=
  match i with
  | none => ∀ j, ¬ t j a x
  | some i => t i a x ∧ ∀ j, Fintype.equivFin ι i ≤ Fintype.equivFin ι j ∨ ¬ t j a x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unique (a : α) (x : E) : ∃! i, first t i a x := by
  classical
  by_cases h : ∃ i, t i a x
  · let S := Finset.univ.filter fun i => t i a x
    have hm (i) : i ∈ S ↔ t i a x := by simp [S]
    obtain ⟨j,hj⟩ := h
    obtain ⟨i,hi,h₁⟩ := Finset.exists_min_image S (Fintype.equivFin ι) ⟨j,(hm _).mpr hj⟩
    have h₂ : first t (some i) a x := by
      refine ⟨(hm _).mp hi,fun j => ?_⟩
      by_cases h : t j a x
      · exact Or.inl (h₁ _ ((hm _).mpr h))
      exact Or.inr h
    refine ⟨some i,h₂,?_⟩
    rintro (_|k) h₃
    · exact (h₃ _ h₂.1).elim
    exact congrArg some ((Fintype.equivFin ι).injective (le_antisymm
      ((h₃.2 _).resolve_right (not_not.mpr h₂.1)) ((h₂.2 _).resolve_right (not_not.mpr h₃.1))))
  push Not at h
  refine ⟨none,h,?_⟩
  rintro (_|k) h'
  · rfl
  exact (h _ h'.1).elim

theorem decision (hs : Encoded s) (h : ∀ i, Decision s (t i)) (i : Option ι) : Decision s (first t i) := by
  cases i with
  | none => exact Decision.all hs (fun j => (h j).not)
  | some i =>
    exact (h i).and (Decision.all hs (fun j =>
      (Decision.parameter hs (fun _ => Fintype.equivFin ι i ≤ Fintype.equivFin ι j)).or (h j).not))

theorem presented (hs : Encoded s) (h : ∀ i, Decision s (t i))
    {K : Set E} (hK : IsCompact K) (hk : ∀ a, s a ⊆ K) :
    Presented (fun z : Option ι × α => whereAt s (first t z.1) z.2) := by
  have he := Encoded.choose (fun i => (decision t hs h i).yes.reparam (Prod.snd : Option ι × α → α)) Prod.fst
  exact he.bounded hK (fun a _ h => hk _ h.1)

end Selection
end Hilbert16.Projection


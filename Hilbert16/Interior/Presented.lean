module

public import Hilbert16.Interior.BasicProduct

@[expose] public section

/-! # Finite unions of compactly presented sets and analytic tests -/

noncomputable section
open Set
namespace Hilbert16.Projection

variable {α β E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

inductive Presented {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (α → Set E) → Prop where
  | empty : Presented (fun _ => ∅)
  | basic {s : α → Set E} : Basic s → Presented s
  | union {s t : α → Set E} : Presented s → Presented t → Presented (fun a => s a ∪ t a)

namespace Presented
variable {s : α → Set E}

theorem uniform {s : α → Set ℝ} (hs : Presented s) : Uniform s := by
  induction hs with
  | empty => exact ⟨0,fun _ => ⟨∅,by simp,by simp [Splits]⟩⟩
  | basic h => exact h.uniform
  | union _ _ ih ih' => exact ih.union ih'

theorem all [Fintype ι] {s : ι → α → Set E} (hs : ∀ i, Presented (s i)) :
    Presented (fun a => ⋃ i, s i a) := by
  classical
  have h (k : Finset ι) : Presented (fun a => ⋃ i ∈ k, s i a) := by
    induction k using Finset.induction_on with
    | empty => simpa using (empty (α := α) (E := E))
    | insert i k _ ih => simpa using (hs i).union ih
  simpa using h Finset.univ

theorem reparam (hs : Presented s) (b : β → α) : Presented (fun i => s (b i)) := by
  induction hs with
  | empty => exact .empty
  | basic h => exact .basic (h.reparam b)
  | union _ _ ih ih' => exact ih.union ih'

theorem map (hs : Presented s) (f : E → F) (hf : ∀ x, AnalyticAt ℝ f x) :
    Presented (fun a => f '' s a) := by
  induction hs with
  | empty => simpa using (empty (α := α) (E := F))
  | basic h => exact .basic (h.map f hf)
  | union _ _ ih ih' => simpa only [image_union] using ih.union ih'

theorem prod {t : α → Set F} (hs : Presented s) (ht : Presented t) :
    Presented (fun a => s a ×ˢ t a) := by
  induction hs with
  | empty => simpa using (empty (α := α) (E := E × F))
  | basic h =>
    induction ht with
    | empty => simpa using (empty (α := α) (E := E × F))
    | basic h' => exact .basic (h.prod h')
    | union _ _ ih ih' => simpa only [prod_union] using ih.union ih'
  | union _ _ ih ih' => simpa only [union_prod] using ih.union ih'

theorem test (hs : Presented s) (p : E → Prop)
    (h : ∀ {s : α → Set E}, Basic s → Basic (fun a => {x ∈ s a | p x})) :
    Presented (fun a => {x ∈ s a | p x}) := by
  induction hs with
  | empty => simpa using (empty (α := α) (E := E))
  | basic h' => exact .basic (h h')
  | @union s t _ _ ih ih' =>
    have he : (fun a => {x ∈ s a ∪ t a | p x}) =
        fun a => {x ∈ s a | p x} ∪ {x ∈ t a | p x} := by
      ext a x
      exact or_and_right
    rw [he]
    exact ih.union ih'

theorem equation [FiniteDimensional ℝ F] (hs : Presented s) (f : E → F)
    (hf : ∀ x, AnalyticAt ℝ f x) : Presented (fun a => {x ∈ s a | f x = 0}) :=
  hs.test _ fun h => h.equation f hf

theorem positive (hs : Presented s) (f : E → ℝ)
    (hf : ∀ x, AnalyticAt ℝ f x) : Presented (fun a => {x ∈ s a | 0 < f x}) :=
  hs.test _ fun h => h.positive f hf

theorem inter [FiniteDimensional ℝ E] {t : α → Set E} (hs : Presented s) (ht : Presented t) :
    Presented (fun a => s a ∩ t a) := by
  have he : (fun a => s a ∩ t a) =
      fun a => Prod.fst '' {z ∈ s a ×ˢ t a | z.1 - z.2 = 0} := by
    ext a x
    constructor
    · exact fun h => ⟨(x,x),⟨h,sub_self _⟩,rfl⟩
    rintro ⟨z,⟨⟨h,h'⟩,he⟩,rfl⟩
    exact ⟨h,(sub_eq_zero.mp he).symm ▸ h'⟩
  rw [he]
  exact ((hs.prod ht).equation _ (fun _ => analyticAt_fst.sub analyticAt_snd)).map _ (fun _ => analyticAt_fst)

end Presented
end Hilbert16.Projection

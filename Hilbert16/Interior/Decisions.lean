module

public import Hilbert16.Interior.KnownOps

@[expose] public section

/-! # Boolean decisions and disjoint choices in a physical domain -/

noncomputable section
open Set
namespace Hilbert16.Projection

variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def whereAt (s : α → Set E) (p : α → E → Prop) (a : α) := {x ∈ s a | p a x}

structure Decision (s : α → Set E) (p : α → E → Prop) : Prop where
  yes : Encoded (whereAt s p)
  no : Encoded (whereAt s (fun a x => ¬ p a x))

variable {s : α → Set E} {p q : α → E → Prop}

namespace Decision

theorem congr (h : Decision s p) (he : ∀ a x, x ∈ s a → (p a x ↔ q a x)) : Decision s q := by
  constructor
  · convert h.yes using 1
    ext a x
    exact and_congr_right fun hx => (he a x hx).symm
  convert h.no using 1
  ext a x
  exact and_congr_right fun hx => (he a x hx).symm.not

theorem not (h : Decision s p) : Decision s (fun a x => ¬ p a x) :=
  ⟨h.no,by simpa using h.yes⟩

theorem parameter (h : Encoded s) (q : α → Prop) : Decision s (fun a _ => q a) := by
  classical
  have H (q : α → Prop) : Encoded (whereAt s (fun a _ => q a)) := by
    have h := (Known.parameter h (fun a => if q a then (0:ℝ) else 1)).equation
    convert h using 1
    ext a x
    simp [whereAt]
  exact ⟨H q,H (fun a => ¬ q a)⟩

variable [FiniteDimensional ℝ E]

theorem and (h : Decision s p) (k : Decision s q) : Decision s (fun a x => p a x ∧ q a x) := by
  constructor
  · convert h.yes.inter k.yes using 1
    ext a x
    simp only [whereAt,mem_inter_iff,mem_ofPred_eq]
    tauto
  convert h.no.union k.no using 1
  ext a x
  simp only [whereAt,mem_union,mem_ofPred_eq]
  tauto

theorem or (h : Decision s p) (k : Decision s q) : Decision s (fun a x => p a x ∨ q a x) :=
  (h.not.and k.not).not.congr fun _ _ _ => by tauto

theorem all {ι : Type} [Fintype ι] {q : ι → α → E → Prop} (hs : Encoded s)
    (h : ∀ i, Decision s (q i)) : Decision s (fun a x => ∀ i, q i a x) := by
  classical
  have H (t : Finset ι) : Decision s (fun a x => ∀ i ∈ t, q i a x) := by
    induction t using Finset.induction_on with
    | empty => simpa using parameter hs (fun _ => True)
    | insert i t _ ih => simpa using (h i).and ih
  simpa using H Finset.univ

theorem restrict {t : α → Set E} (h : Decision s p) (ht : Encoded t) (he : ∀ a, t a ⊆ s a) :
    Decision t p := by
  have H (q) (h : Encoded (whereAt s q)) : Encoded (whereAt t q) := by
    convert ht.inter h using 1
    ext a x
    exact ⟨fun h => ⟨h.1,he a h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  exact ⟨H _ h.yes,H _ h.no⟩

end Decision

namespace Known

variable {f g : α → E → ℝ}

theorem test (h : Known s f) : Decision s (fun a x => 0 < f a x) := by
  refine ⟨h.positive,?_⟩
  convert h.equation.union h.neg.positive using 1
  ext a x
  simp only [whereAt,mem_union,mem_ofPred_eq,not_lt,neg_pos,le_iff_eq_or_lt,and_or_left]

variable [FiniteDimensional ℝ E]

theorem lt (h : Known s f) (k : Known s g) : Decision s (fun a x => f a x < g a x) :=
  (k.sub h).test.congr fun _ _ _ => sub_pos

theorem le (h : Known s f) (k : Known s g) : Decision s (fun a x => f a x ≤ g a x) :=
  (k.lt h).not.congr fun _ _ _ => not_lt

theorem eq (h : Known s f) (k : Known s g) : Decision s (fun a x => f a x = g a x) :=
  ((h.le k).and (k.le h)).congr fun _ _ _ => le_antisymm_iff.symm

theorem nonzero (h : Known s f) : Decision s (fun a x => f a x ≠ 0) := (h.eq (const h.domain 0)).not

end Known
end Hilbert16.Projection

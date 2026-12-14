module

public import Hilbert16.Interior.Projections
public import Hilbert16.Interior.Cuts
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

/-!
# Uniformly bounded partitions pass to pointwise limits

Any two sample points with different truth values require a cut
between them. These are closed conditions on a finite tuple
of cuts in the compact extended real line.
-/

noncomputable section
open Set
namespace Hilbert16.Projection

variable {A : Set ℝ} {S : Finset ℝ}

theorem Splits.crossing (h : Splits S A) {x y : ℝ} (hxy : x ≤ y)
    (hn : ¬ (x ∈ A ↔ y ∈ A)) : ∃ w ∈ S, w ∈ Icc x y := by
  by_contra! he
  exact hn (h ordConnected_Icc (fun w hw hs => he w hs hw)
    x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy))

def Crossing (A : Set ℝ) := {p : ℝ × ℝ // p.1 ≤ p.2 ∧ ¬ (p.1 ∈ A ↔ p.2 ∈ A)}

theorem of_crossings (h : ∀ x : Crossing A, ∃ w ∈ S, w ∈ Icc x.val.1 x.val.2) : Splits S A := by
  intro I hi hs x hx y hy
  have H {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) : x ∈ A ↔ y ∈ A := by
    by_contra he
    obtain ⟨w,hw,hm⟩ := h ⟨(x,y),hxy,he⟩
    exact hs _ (hi.out hx hy hm) hw
  rcases le_total x y with h|h
  · exact H hx hy h
  exact (H hy hx h).symm

theorem finite_samples {n : ℕ}
    (h : ∀ t : Finset ℝ, ∃ B : Set ℝ, ∃ S : Finset ℝ, S.card ≤ n ∧ Splits S B ∧
      ∀ x ∈ t, x ∈ A ↔ x ∈ B) : ∃ S : Finset ℝ, S.card ≤ n ∧ Splits S A := by
  classical
  let C := Crossing A
  let F (x : C) := ⋃ i : Fin n, (fun z : Fin n → EReal => z i) ⁻¹' Icc (x.val.1 : EReal) x.val.2
  have hf (x) : IsClosed (F x) := isClosed_iUnion_of_finite fun i => isClosed_Icc.preimage (continuous_apply i)
  have he (s : Finset C) : (⋂ i ∈ s, F i).Nonempty := by
    let t := s.image (fun x => x.val.1) ∪ s.image (fun x => x.val.2)
    obtain ⟨B,S,hn,hh,hb⟩ := h t
    obtain ⟨z,hz⟩ := Geometry.Cuts.enumerate S hn
    refine ⟨fun i => (z i : EReal),mem_iInter₂.mpr fun x hx => ?_⟩
    have h₁ := hb _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    have h₂ := hb _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    obtain ⟨w,hw,hw'⟩ := hh.crossing x.property.1
      (fun h' => x.property.2 (h₁.trans (h'.trans h₂.symm)))
    obtain ⟨i,rfl⟩ := hz w hw
    exact mem_iUnion.mpr ⟨i,EReal.coe_le_coe_iff.mpr hw'.1,EReal.coe_le_coe_iff.mpr hw'.2⟩
  obtain ⟨z,hz⟩ := CompactSpace.iInter_nonempty hf he
  let S := Finset.univ.image (fun i => (z i).toReal)
  have hn : S.card ≤ n := Finset.card_image_le.trans_eq (by simp)
  refine ⟨S,hn,of_crossings fun x => ?_⟩
  obtain ⟨i,h₁,h₂⟩ := mem_iUnion.mp (mem_iInter.mp hz x)
  have ht : z i ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h₂
  have hb : z i ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h₁
  refine ⟨(z i).toReal,Finset.mem_image_of_mem _ (Finset.mem_univ i),?_,?_⟩
  · exact EReal.toReal_le_toReal h₁ (EReal.coe_ne_bot _) ht
  exact EReal.toReal_le_toReal h₂ hb (EReal.coe_ne_top _)

theorem Uniform.of_samples {α β : Type} {s : α → Set ℝ} {t : β → Set ℝ} (ht : Uniform t)
    (h : ∀ a (k : Finset ℝ), ∃ b, ∀ x ∈ k, x ∈ s a ↔ x ∈ t b) : Uniform s := by
  obtain ⟨n,hn⟩ := ht
  refine ⟨n,fun a => finite_samples fun k => ?_⟩
  obtain ⟨b,hb⟩ := h a k
  obtain ⟨S,hs,hs'⟩ := hn b
  exact ⟨t b,S,hs,hs',hb⟩

end Hilbert16.Projection

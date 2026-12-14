module

public import Hilbert16.Insertion.SignedRebuild
public import Hilbert16.Insertion.Lower

@[expose] public section

/-! The bounded part of a signed algebra is closed under all
independent derivatives and inversion at regular points. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (C : A.Contacts F m)
  {K : GraphRules} (D : K.Differential) (W : K.WidthRules)

structure Leaf (K : GraphRules) (B : Chart) (f : B.Scalar) : Prop where
  signed : K.Signed B f
  bounded : B.box.BoundedValues f

namespace Leaf
variable {f g : B.Scalar} (h : K.Leaf B f)

include h in
theorem limit : ∃ a, Tendsto f B.box.ranges (𝓝 a) := by
  obtain ⟨_,_,he⟩ := h.signed.differentiated.bounded h.bounded
  exact ⟨_,he.values⟩

include D W h in
theorem core : Core B.box.ranges f := D.core W h.signed h.bounded

theorem const (hf : K.Signed B f) (v : ℝ) : K.Leaf B (fun _ => v) :=
  ⟨hf.from_mem (hf.constant v),bounded_of_limit tendsto_const_nhds⟩

include h in
theorem add (t : K.Leaf B g) : K.Leaf B (f+g) := by
  obtain ⟨_,hf⟩ := h.limit
  obtain ⟨_,hg⟩ := t.limit
  exact ⟨h.signed.from_mem ((K.algebra B).add_mem h.signed.mem t.signed.mem),bounded_of_limit (hf.add hg)⟩

include h in
theorem neg : K.Leaf B (-f) := by
  obtain ⟨_,hf⟩ := h.limit
  exact ⟨h.signed.from_mem ((K.algebra B).neg_mem h.signed.mem),bounded_of_limit hf.neg⟩

include h in
theorem mul (t : K.Leaf B g) : K.Leaf B (f*g) := by
  obtain ⟨_,hf⟩ := h.limit
  obtain ⟨_,hg⟩ := t.limit
  exact ⟨h.signed.from_mem ((K.algebra B).mul_mem h.signed.mem t.signed.mem),bounded_of_limit (hf.mul hg)⟩

include h in
theorem pow (n : ℕ) : K.Leaf B (f^n) := by
  obtain ⟨_,hf⟩ := h.limit
  exact ⟨h.signed.from_mem ((K.algebra B).pow_mem h.signed.mem n),bounded_of_limit (hf.pow n)⟩

include D h in
theorem inv (hs : B.box.Stable f) : K.Leaf B f⁻¹ := by
  obtain ⟨c,hc,ht⟩ := hs
  exact ⟨D.inv h.signed ⟨c,hc,ht⟩,bounded_slice ((ht.inv₀ hc).abs.eventually (eventually_le_nhds (lt_add_one _)))⟩

include D W h in
theorem diff (v : B.box.X × B.box.Y) : K.Leaf B (Scales.diff f v) :=
  ⟨D.partials h.signed v,partial_bounded (W.slope h.signed h.bounded) v⟩

theorem weight (hf : K.Signed B f) {a : Exponent B.n} (ha : 0 ≤ a) : K.Leaf B (B.W.monomial a) := by
  rcases ha.eq_or_lt with he|ha
  · rw [← he,B.W.one]; exact const hf 1
  exact ⟨hf.weight a,bounded_of_limit (B.W.small ha _)⟩

theorem sum {I : Type*} (hf : K.Signed B f) {u : I → B.Scalar} (s : Finset I)
    (ht : ∀ i ∈ s, K.Leaf B (u i)) : K.Leaf B (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact const hf 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ht _ (Finset.mem_insert_self ..)).add (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))

theorem pivot (hF : K.Signed B F) : K.Leaf B (Insertion.pivot C) :=
  ⟨Signed.pivot C hF,bounded_of_limit (A.root_contact C).base⟩

include D W h in
theorem iterate (hF : K.Signed B F) (j : ℕ) : K.Leaf B (Insertion.iterate C f j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Insertion.iterate,div_eq_mul_inv]
    exact (ih.diff D W _).mul (((pivot C hF).diff D W _).inv D (Signed.jacobian C hF))

end Leaf
end Hilbert16.Insertion.GraphRules

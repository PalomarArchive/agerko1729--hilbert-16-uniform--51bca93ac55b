module

public import Hilbert16.Interior.PoleSubdivision

@[expose] public section

/-!
# Local tests suffice for a finite subdivision

A generic ultrafilter avoids every tested family with
empty fibre interiors. Finitely many successful local
tests, together with finitely many empty-interior pieces,
suffice to cover the whole square.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Scene
open Projection Dulac

variable {α : Type}
abbrev Point (α : Type) := α × Plane
abbrev Test (α : Type) := α → Plane → Prop
def square (_ : α) : Set Plane := ball 0 1

theorem encoded : Encoded (square (α := α)) :=
  (Poles.Initial.encoded_square (m := 0)).reparam (fun _ : α => 0)

def region (t : Test α) := whereAt square t
def thin (t : Test α) := ∀ p, interior (region t p) = ∅

structure Generic (α : Type) where
  filter : Ultrafilter (Point α)
  inside : ∀ᶠ (z : Point α) in filter, z.2 ∈ square z.1
  avoids : ∀ t : Test α, Decision square t → thin t → ∀ᶠ (z : Point α) in filter, ¬ t z.1 z.2

def Supports (U : Generic α) (t : Test α) := ∀ᶠ (z : Point α) in U.filter, t z.1 z.2

theorem finite {good : Test α → Prop}
    (h : ∀ U : Generic α, ∃ t : Test α, Decision square t ∧ Supports U t ∧ good t) :
    ∃ n, ∃ t : Fin n → Test α, (∀ i, Decision square (t i) ∧ (thin (t i) ∨ good (t i))) ∧
      ∀ p x, x ∈ square p → ∃ i, t i p x := by
  classical
  let A := {t : Test α // Decision square t ∧ (thin t ∨ good t)}
  let X := {z : Point α // z.2 ∈ square z.1}
  let f := fun (t : A) (z : X) => t.val z.val.1 z.val.2
  have H (L : Ultrafilter X) : ∃ i, ∀ᶠ x in L, f i x := by
    let U := L.map (Subtype.val : X → Point α)
    have hv : ∀ᶠ (z : Point α) in U, z.2 ∈ square z.1 := show ∀ᶠ (z : X) in L, z.val.2 ∈ square z.val.1 from .of_forall fun z => z.property
    by_cases hn : ∀ t : Test α, Decision square t → thin t → ∀ᶠ (z : Point α) in U, ¬ t z.1 z.2
    · obtain ⟨t,hd,ht,hg⟩ := h ⟨U,hv,hn⟩
      exact ⟨⟨t,hd,Or.inr hg⟩,ht⟩
    obtain ⟨t,hn⟩ := not_forall.mp hn
    obtain ⟨hd,hn⟩ := not_imp.mp hn
    obtain ⟨hh,hn⟩ := not_imp.mp hn
    have he : ∀ᶠ (z : Point α) in U, t z.1 z.2 := (Ultrafilter.eventually_not.mpr hn).mono fun _ h => not_not.mp h
    exact ⟨⟨t,hd,Or.inl hh⟩,he⟩
  obtain ⟨S,hS⟩ := Base.finite_tests f H
  let e := Fintype.equivFin ↥S
  refine ⟨_,fun i => (e.symm i).val.val,fun i => (e.symm i).val.property,fun p x hx => ?_⟩
  obtain ⟨i,hi,h⟩ := hS ⟨(p,x),hx⟩
  exact ⟨e ⟨i,hi⟩,by simpa [f] using h⟩

private theorem graph_thin {t : Test α} (f : α → ℝ → ℝ)
    (h : ∀ p z, t p z → z.2 = f p z.1) : thin t := by
  intro p
  refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  have ht : ContinuousAt (fun y : ℝ => (z.1,y)) z.2 := continuousAt_const.prodMk continuousAt_id
  have he := ht.tendsto.eventually (show ∀ᶠ y in 𝓝 (z.1,z.2), y ∈ region t p from mem_interior_iff_mem_nhds.mp hz)
  have hh : {f p z.1} ∈ 𝓝 z.2 := he.mono fun _ hx => h _ _ hx.2
  obtain ⟨l,u,⟨hl,hu⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  exact (Ioo_infinite (hl.trans hu)).mono hi (finite_singleton _)

namespace Generic

variable (U : Generic α)

theorem graph {t : Test α} (ht : Decision square t) (f : α → ℝ → ℝ)
    (h : ∀ p z, t p z → z.2 = f p z.1) : ∀ᶠ (z : Point α) in U.filter, ¬ t z.1 z.2 :=
  U.avoids t ht (graph_thin f h)

theorem coordinate (c : α → ℝ) : ∀ᶠ (z : Point α) in U.filter, z.2.1 ≠ c z.1 := by
  let t := fun a (z : Plane) => z.1 = c a
  refine U.avoids t ((Known.ident encoded).fst.eq (Known.parameter encoded c)) ?_
  intro p
  refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  have ht : ContinuousAt (fun x : ℝ => (x,z.2)) z.1 := continuousAt_id.prodMk continuousAt_const
  have he := ht.tendsto.eventually (show ∀ᶠ y in 𝓝 (z.1,z.2), y ∈ region t p from mem_interior_iff_mem_nhds.mp hz)
  have hh : {c p} ∈ 𝓝 z.1 := he.mono fun _ hx => hx.2
  obtain ⟨l,u,⟨hl,hu⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  exact (Ioo_infinite (hl.trans hu)).mono hi (finite_singleton _)

theorem cuts {n : ℕ} (S : α → Finset ℝ) (hc : ∀ p, (S p).card ≤ n) :
    ∀ᶠ (z : Point α) in U.filter, z.2.1 ∉ S z.1 := by
  choose f hf using fun p => Geometry.Cuts.enumerate (S p) (hc p)
  have h := eventually_all.mpr fun i => U.coordinate (fun p => f p i)
  filter_upwards [h] with z h hz
  obtain ⟨i,hi⟩ := hf _ _ hz
  exact h i hi.symm

end Generic
end Hilbert16.Interior.Scene

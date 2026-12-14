module

public import Hilbert16.Flags.GraphRules

@[expose] public section

/-! A signed graph calculus supplies the differential and center stages
of the floor induction. Further geometric records may be added. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination
variable (K : GraphRules) (R : Elimination.Records)

def Pull (B D : Chart) (r : B.box.Change D.box) := ∀ {F}, K.Signed B F → K.Signed D (F ∘ r.map)

def records : Elimination.Records where
  holds B D r L := R.holds B D r L ∧ K.Pull B D r
  sub B σ hs L := ⟨R.sub B σ hs L,fun h => h.sub σ hs⟩
  compose B D E r s L h g := ⟨R.compose B D E r s L h.1 g.1,fun f => g.2 (h.2 f)⟩

def language : Language where
  records := K.records R
  eligible B F := K.Signed B F ∧ B.box.BoundedValues F
  normal := K.Signed
  site := K.Placed

theorem first (B : Chart) (F : B.Scalar) (hf : (K.language R).eligible B F) :
    B.box.Identical F ∨ ∃ H : B.W.First F, 0 ≤ H.order ∧
      (K.language R).normal B (B.W.normalize H.order F) ∧ B.W.Differentiated (B.W.normalize H.order F) := by
  rcases hf.1.order with hz|⟨⟨H⟩⟩
  · exact Or.inl (Box.identical_of_nearby hz)
  have hn := hf.1.normalize H.order
  exact Or.inr ⟨H,H.nonneg hf.2,hn,hn.differentiated⟩

theorem site (B : Chart) (F : B.Scalar) (hf : (K.language R).normal B F)
    (A : B.box.Axis) (m : ℕ) (hc : Nonempty (A.Contacts F m)) : ∃ S : Site B F A m, (K.language R).site S := by
  cases hf with
  | intro G hg hf =>
    obtain ⟨C⟩ := hc
    obtain ⟨H,hh,he,ht,hk⟩ := K.lower G hg hf C
    exact ⟨_,Placed.intro G hg hf C H hh he ht hk⟩

variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)

theorem mass (hs : (K.language R).site S) : (K.language R).eligible S.lower S.C.H := by
  cases hs with
  | @intro α D B G hg F hf A m C H hh hc he pull =>
    refine ⟨Signed.intro H hh ?_,Box.bounded_of_limit C.mass_limit⟩
    have hm (j) : (fun p => C.coeff p j) ∈ K.algebra H.chart := by
      have ht : Scales.jet F j (A.e (0,1)) ∘ StateGraph.embed C = fun p => C.coeff p j := by
        funext p; exact A.axial_vertical (fun y => F (p.1,y)) p.2 (C.base p) j
      rw [← ht]
      exact pull _ (K.jet G hg hf _ _)
    have he : C.H = ∑ j ∈ Finset.range (m-1), (fun p => C.coeff p j)^power m j := by
      funext p; simp only [Contact.H,Elimination.mass,Finset.sum_apply,Pi.pow_apply]
    change C.H ∈ K.algebra H.chart
    rw [he]
    exact (K.algebra H.chart).sum_mem fun j _ => (K.algebra H.chart).pow_mem (hm j) _

theorem restrict (hs : (K.language R).site S) :
    (K.language R).eligible S.lower (Box.Axis.restrict S.C) := by
  cases hs with
  | @intro α D B G hg F hf A m C H hh hc he pull =>
    refine ⟨Signed.intro H hh (pull _ hf),?_⟩
    have ht := C.coeff_limit (j := 0) (by have := C.order; omega)
    apply Box.bounded_of_limit (c := 0)
    refine ht.congr' (Eventually.of_forall fun p => ?_)
    simp only [Contact.coeff,vertical,Elimination.jet,iteratedDeriv_zero]
    rfl

theorem expanded (hs : (K.language R).site S) (hl : ∃ L : HitFloor, L.Visible S.mass)
    (D : Chart) (r : A.rest.Change D.box) (hr : (K.records R).Valid S.lower D r S.C.H)
    (a : Flags.Exponent D.n) : D.W.Asymptotic (D.W.normalize a (S.C.H ∘ r.map)) := by
  obtain ⟨L,hL⟩ := hl
  exact (((hr.2 L hL).2 (K.mass R S hs).1).normalize a).asymptotic

end Hilbert16.Insertion.GraphRules



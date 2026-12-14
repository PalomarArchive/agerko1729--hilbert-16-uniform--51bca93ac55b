module

public import Hilbert16.Insertion.AlgebraLeaf

@[expose] public section

/-! The input to the lower-dimensional call and every mixed derivative
of a restricted core have differential representatives on the calling chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (C : A.Contacts F m)
  {K : GraphRules} (D : K.Differential) (W : K.WidthRules)
open Scales
variable (h : K.Signed B F) {f : B.Scalar}

def preMass (_C : A.Contacts F m) : B.Scalar :=
  ∑ j ∈ Finset.range (m-1), (Scales.jet F j A.dir)^power m j

theorem preMass_eq : preMass C ∘ StateGraph.embed C = C.H := by
  funext z
  simp only [preMass,Contact.H,Elimination.mass,comp_apply,Finset.sum_apply,Pi.pow_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (· ^ power m i) (congrFun (A.jets i) (z,C.base z))

include h in
theorem preMass_leaf : K.Leaf B (preMass C) := by
  apply Leaf.sum h (Finset.range (m-1))
  intro j hj
  have hm : j < m := by have := Finset.mem_range.mp hj; omega
  have hs : K.Signed B (Scales.jet F j A.dir) := by
    cases h with
    | intro G hg hf => exact .intro G hg (K.jet G hg hf _ _)
  exact (Leaf.mk hs (bounded_of_limit (A.jets_limit (C.low j hm)))).pow _

def tangent (v : A.rest.X × A.rest.Y) (f : B.Scalar) :=
  Scales.diff f (A.flat v) - Scales.diff (Insertion.pivot C) (A.flat v) * Insertion.iterate C f 1

include D W h in
theorem tangent_leaf (v : A.rest.X × A.rest.Y) (hf : K.Leaf B f) : K.Leaf B (tangent C v f) := by
  rw [tangent,sub_eq_add_neg]
  exact (hf.diff D W _).add ((((Leaf.pivot C h).diff D W _).mul (Leaf.iterate C D W hf h 1)).neg)

include h in
theorem tangent_eq (v : A.rest.X × A.rest.Y) (hf : K.Signed B f) :
    diff (f ∘ StateGraph.embed C) v =ᶠ[A.rest.nearby] tangent C v f ∘ StateGraph.embed C := by
  have ht := A.root_contact C
  have ha := (Signed.pivot C h).differentiated.analytic
  have hb := eventually_bind.mpr (hf.differentiated.analytic.mono fun _ h => h.eventually_analyticAt)
  filter_upwards [ht.derivative ha v,ht.near_analytic,ht.nearby.eventually hb] with z he hx hz
  have hv := Axis.diff_plan hx.differentiableAt hz.differentiableAt v
  rw [he] at hv
  change diff (f ∘ A.plan C.base) v z =
    diff f (A.flat v) (A.plan C.base z) - diff (pivot C) (A.flat v) (A.plan C.base z) *
      (diff f (0,A.dir) (A.plan C.base z) / diff (pivot C) (0,A.dir) (A.plan C.base z))
  rw [hv]; dsimp only [pivot,comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.inv_apply]; ring

end Hilbert16.Insertion.GraphRules

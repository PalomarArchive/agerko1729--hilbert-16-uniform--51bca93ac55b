module

public import Hilbert16.Flags.Intrinsic.Changes

@[expose] public section

/-! At a real scalar solve, remember precisely the inherited
differential fields on the new graph. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Elimination Flags Box.GermRing
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
  {A : B.Axis} (u : A.rest.Scalar) (H : StateGraph D A.rest) {F K : B.Scalar}

def mark (s : Set B.Scalar) : StateGraph D B := { G with seeds := s }

structure Restricts : Prop where
  first : H.free = G.free
  center : H.c = G.c
  state : H.state =ᶠ[A.rest.nearby] G.state ∘ A.plan u
  seeds : H.seeds = (fun f => f ∘ A.plan u) '' (G.chart.generated.full : Set B.Scalar)

variable {u H}
theorem restricts (k : A.RootGraph K u) : ∃ H : StateGraph D A.rest,G.Restricts u H := by
  have ht := G.target.comp k.plan_goes
  have ha := (k.plan_goes.eventually G.analytic).and k.plan_analytic
  obtain ⟨H,he,hc,hg⟩ := exists_state (J:=A.rest) G.free G.inputs G.total _ _ ht
    (ha.mono fun _ h => h.1.comp h.2)
  let s := (fun f => f ∘ A.plan u) '' (G.chart.generated.full : Set B.Scalar)
  exact ⟨H.mark s,he,hc,eventually_bind.mpr hg,rfl⟩

namespace Restricts
variable {G} (h : G.Restricts u H)
include h

lemma push : H.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u := by
  filter_upwards [h.state] with x hx
  exact Prod.ext (DFunLike.congr_fun h.first x.1) hx

theorem pull (k : A.RootGraph K u) (hk : K ∈ G.chart.generated.full)
    (hf : F ∈ G.chart.generated.full) : F ∘ A.plan u ∈ H.chart.generated.full := by
  apply Box.GermRing.pull G.chart.generates.operates hk k _ hf
  intro f hf
  exact H.chart.generates.seeds _ (show f ∘ A.plan u ∈ H.seeds by rw [h.seeds];exact ⟨f,hf,rfl⟩)

end Restricts
end Hilbert16.Insertion.StateGraph

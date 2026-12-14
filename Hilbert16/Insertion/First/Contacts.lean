module

public import Hilbert16.Insertion.First.Axis

@[expose] public section

/-! The transported equation has exactly the same transverse
jets and an implicit pivot on the active chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)

namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)

abbrev arrow := P.old.prodMap (ContinuousLinearMap.id ℝ ℝ)

theorem field_eq : P.axis.field P.field = A.field F ∘ P.arrow :=
  funext fun q => congrArg F (P.recover q)

theorem vertical_eq (j : ℕ) : vertical (P.axis.field P.field) j =
    vertical (A.field F) j ∘ P.arrow := by
  rw [P.field_eq]; rfl

theorem jets (j : ℕ) : Scales.jet P.field j P.axis.dir = Scales.jet F j A.dir ∘ P.map := by
  funext z
  rw [← P.axis.put_unpack z]
  let q := P.axis.unpack z
  have he := congrFun (P.axis.jets (F := P.field) j) q
  rw [P.vertical_eq,← A.jets] at he
  exact he.trans (congrArg (Scales.jet F j A.dir) (P.recover q).symm)

theorem exists_contacts : Nonempty (P.axis.Contacts P.field m) := by
  have ht : Tendsto P.arrow (P.axis.rest.ranges ×ˢ 𝓝 P.axis.t) (A.rest.ranges ×ˢ 𝓝 A.t) := by
    rw [P.time]
    exact (((W.goes c).comp P.inner).comp tendsto_fst).prodMk tendsto_snd
  refine exists_contact C.C.order C.C.nonzero ?_ ?_ ?_
  · rw [P.field_eq]
    exact (ht.eventually C.C.analytic).mono fun z hz => hz.comp (P.arrow.analyticAt _)
  · rw [P.vertical_eq]
    exact C.C.top.comp ht
  intro j hj
  rw [P.vertical_eq]
  exact (C.C.low _ hj).comp ht

def contacts := P.exists_contacts.some
abbrev residual := pivot C.C ∘ P.map
theorem pivot_eq : pivot P.contacts = P.residual := P.jets _

theorem calculated {J : HitFloor} {S : P.top.fields}
    (ha : P.field ∈ K.algebra P.top.chart) (hf : Calculated P.top.chart J S P.field) :
    Calculated P.top.chart J S P.residual := by
  rw [← P.pivot_eq]
  exact hf.pivot _ (K.analytic P.G P.good ha)

end Start
end Hilbert16.Insertion.Vertex.Centre

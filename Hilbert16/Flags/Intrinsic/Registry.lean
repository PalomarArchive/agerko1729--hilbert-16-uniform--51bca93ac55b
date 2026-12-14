module

public import Hilbert16.Flags.Intrinsic.FolioPull

@[expose] public section

/-! Register criterion for the analytic realization protocol.
Analytic operations and signed powers are derived, including
after every regular scalar restriction. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer

structure Registry where
  valid : ∀ {α D B} {G : StateGraph (α:=α) D B} {ι} [Fintype ι],G.Folio ι → Prop
  tests : ∀ {α D B} {G : StateGraph (α:=α) D B} {ι} [Fintype ι] {P : G.Folio ι},valid P → P.Tests
  controls : ∀ {α D B} {G : StateGraph (α:=α) D B} {ι} [Fintype ι] {P : G.Folio ι},valid P → P.Controls
  start : ∀ {α D B} {G : StateGraph (α:=α) D B},G.AffineState →
    ∃ bg,∃ C : Folio.Collection (D:=D) bg,G.Linked bg ∧ valid (Folio.start G bg C)
  solve : ∀ {α D B} {G : StateGraph (α:=α) D B} {T : Parameter} {H : StateGraph D (T.box B)} {f u} {ι} [Fintype ι] {P : H.Folio ι},
    G.RealPivot T H f u → valid P → P.Basics → f ∈ P.algebra.full →
    ∃ Q : G.Folio ι,valid Q ∧ P.Pulls Q (T.sectionAt u)

namespace Registry
variable (S : Registry) {α : Type} {B : Box} {D : System α}

def effective (G : StateGraph D B) (R : B.GermRing) :=
  ∃ (ι : Type) (_ : Fintype ι) (P : G.Folio ι),S.valid P ∧ P.Basics ∧ R = P.algebra

def protocol : Protocol where
  valid := S.effective
  ordinary := by
    rintro α D B G _ ⟨ι,hi,P,_,hb,rfl⟩
    exact hb.ordinary
  power := by
    rintro α D B G _ ⟨ι,hi,P,_,hb,rfl⟩
    exact hb.power
  operates := by
    rintro α D B G _ ⟨ι,hi,P,hv,_,rfl⟩
    exact Folio.Tests.operates (P:=P) (S.tests hv) (S.controls hv)
  report := by
    rintro α D B G _ ⟨ι,hi,P,hv,_,rfl⟩
    exact Folio.Tests.reports (P:=P) (S.tests hv)
  initial := by
    intro α D B G hg
    obtain ⟨bg,C,h,hv⟩ := S.start hg
    exact ⟨_,bg,⟨_,_,_,hv,C.basics h,rfl⟩,h,fun hf => C.covers h hf⟩
  solve := by
    rintro α D B G T H F u _ ht ⟨ι,hi,P,hv,hb,rfl⟩ hf
    obtain ⟨Q,hq,hp⟩ := S.solve ht hv hb hf
    exact ⟨_,⟨ι,hi,Q,hq,hp.basics ht hb,rfl⟩,fun f hf => hp f (Box.GermRing.mem hf)⟩

end Registry
end Hilbert16.Insertion.StateGraph

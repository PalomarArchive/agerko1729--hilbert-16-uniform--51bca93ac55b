module

public import Hilbert16.Flags.Intrinsic.AxisPulls
public import Hilbert16.Flags.Intrinsic.AxisOperation

@[expose] public section

/-! A sufficient register criterion retaining holomorphy at
the actual receding probes after every regular scalar solve. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer

structure AxisRegistry where
  valid : ∀ {α D B} {G : StateGraph (α:=α) D B} {ι} [Fintype ι],G.Folio ι → Filter (Point D.n (ι→ℂ)) → Prop
  tests : ∀ {α D B} {G : StateGraph (α:=α) D B} {ι} [Fintype ι] {P : G.Folio ι} {s},valid P s → P.AxisTests s
  start : ∀ {α D B} {G : StateGraph (α:=α) D B},G.AffineState →
    ∃ bg,∃ C : Folio.Collection (D:=D) bg,∃ s ≤ D.wide.interiorFilter bg (incline B.Y B.b),
      G.Linked bg ∧ valid (Folio.start G bg C) s
  solve : ∀ {α D B} {G : StateGraph (α:=α) D B} {T : Parameter} {H : StateGraph D (T.box B)} {f u} {ι} [Fintype ι] {P : H.Folio ι} {s},
    G.RealPivot T H f u → valid P s → P.AxisBasics s → f ∈ (P.axisRing s).full →
    ∃ Q : G.Folio ι,∃ t,valid Q t ∧ P.AxisPulls s Q t (T.sectionAt u)

namespace AxisRegistry
variable (R : AxisRegistry) {α : Type} {B : Box} {D : System α}

def effective (G : StateGraph D B) (S : B.GermRing) :=
  ∃ (ι : Type) (_ : Fintype ι) (P : G.Folio ι) (s : Filter (Point D.n (ι→ℂ))),R.valid P s ∧ P.AxisBasics s ∧ S = P.axisRing s

def protocol : Protocol where
  valid := R.effective
  ordinary := by
    rintro α D B G _ ⟨ι,hi,P,s,_,hb,rfl⟩
    exact hb.ordinary
  power := by
    rintro α D B G _ ⟨ι,hi,P,s,_,hb,rfl⟩
    exact hb.power
  operates := by
    rintro α D B G _ ⟨ι,hi,P,s,hv,_,rfl⟩
    exact Folio.AxisTests.operates (P:=P) (R.tests hv)
  report := by
    rintro α D B G _ ⟨ι,hi,P,s,hv,_,rfl⟩
    exact Folio.AxisTests.reports (P:=P) (R.tests hv)
  initial := by
    intro α D B G hg
    obtain ⟨bg,C,s,hs,h,hv⟩ := R.start hg
    exact ⟨_,bg,⟨_,_,_,s,hv,C.axis_basics h hs,rfl⟩,h,fun hf => C.axis_cover h hs hf⟩
  solve := by
    rintro α D B G T H F u _ ht ⟨ι,hi,P,s,hv,hb,rfl⟩ hf
    obtain ⟨Q,t,hq,hp⟩ := R.solve ht hv hb hf
    exact ⟨_,⟨ι,hi,Q,t,hq,hp.basics ht hb,rfl⟩,fun f hf => hp f (Box.GermRing.mem hf)⟩

end AxisRegistry
end Hilbert16.Insertion.StateGraph

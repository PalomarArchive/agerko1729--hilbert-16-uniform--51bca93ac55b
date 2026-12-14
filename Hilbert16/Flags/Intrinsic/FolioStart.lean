module

public import Hilbert16.Flags.Intrinsic.JetTarget
public import Hilbert16.Flags.Intrinsic.FolioOperation
public import Hilbert16.Flags.FirstRegister

@[expose] public section

/-! Every displaced and regular affine input is in a
register algebra accepting the eventual initial tests. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Complexify Elimination Transfer
variable {α ι : Type} [Fintype ι] {D : System α} {B : Box} (G : StateGraph D B)
  (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)

structure Collection where
  τ : Type
  m : Filter τ
  regs : τ → D.wide.Register bg (realCoords B.Y B.b)
  accepts : ∀ M,∀ᶠ t in m,(regs t).Fewer (Register.first D.wide M bg (realCoords B.Y B.b))

def start (C : Collection (D:=D) bg) : G.Folio (Fin (Module.finrank ℝ B.Y)) where
  y := realCoords B.Y B.b
  bg := bg
  ρ := id
  analytic := analyticAt_id
  view := G.pointAt (incline B.Y) Prod.snd
  τ := C.τ
  m := C.m
  regs := C.regs

variable {G bg} (C : Collection (D:=D) bg) {F : B.X × B.Y → ℂ} {f : B.Scalar}

theorem Collection.covers (h : G.Linked bg) (hf : G.InitialValue bg F) :
    (start G bg C).Presented F := by
  obtain ⟨M,J,U,hJ,hu,he⟩ := hf.target h
  have hv := (hu M le_rfl J Subset.rfl).register
  refine ⟨U,⟨⟨J,hJ,?_⟩,(C.accepts M).mono fun _ h => h.checked hv.checked⟩,he⟩
  simpa only [start,image_id] using hv.legal

structure Basics (P : G.Folio ι) : Prop where
  ordinary : ∀ {g : B.Y → ℝ},AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ P.algebra.ring
  power : ∀ a,G.W.monomial a ∈ P.algebra.ring

theorem Collection.basics (h : G.Linked bg) : (start G bg C).Basics :=
  ⟨fun hg => C.covers h (.ordinary (G.W.regular_ordinary hg)),
    fun a => C.covers h (.ordinary (G.W.regular_monomial a))⟩

end Hilbert16.Insertion.StateGraph.Folio

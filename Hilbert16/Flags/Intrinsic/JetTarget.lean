module

public import Hilbert16.Insertion.Wide
public import Hilbert16.Flags.RuleTargets
public import Hilbert16.Flags.Intrinsic.Flat
public import Hilbert16.Flags.Intrinsic.JetArithmetic
public import Hilbert16.Flags.Differentiate.Iterate
public import Hilbert16.Flags.RealBackground

@[expose] public section

/-! Affine chart inputs are represented by one tree satisfying
all transition and freezing estimates on every smaller domain. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {F : B.X × B.Y → ℂ}

theorem JetPresented.target (h : G.JetPresented bg F) (hg : G.Linked bg) :
    ∃ M J U,J ∈ 𝓝 (incline B.Y B.b) ∧
      (∀ M' ≥ M,∀ K ⊆ J,D.wide.TargetTree M' (realCoords B.Y B.b) bg K U le_rfl) ∧
      U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] F := by
  obtain ⟨U,J,hJ,⟨hu,k,A,hf⟩,he⟩ := h
  obtain ⟨M,hM⟩ := D.wide.exists_fixed
  refine ⟨max M A,J,U,hJ,?_,he⟩
  intro E hE K hK
  have hc : D.wide.FreezeContext E (realCoords B.Y B.b) bg :=
    ⟨hM.widen ((le_max_left ..).trans hE),hg.analytic,hg.symmetric⟩
  have ht := D.wide_rule.symm.target_tree hc hJ hu hf ((le_max_right ..).trans hE)
  exact ⟨(hu.restrict hK).legal,ht.border,ht.frozen⟩

theorem InitialValue.target (h : G.InitialValue bg F) (hg : G.Linked bg) :
    ∃ M J U,J ∈ 𝓝 (incline B.Y B.b) ∧
      (∀ M' ≥ M,∀ K ⊆ J,D.wide.TargetTree M' (realCoords B.Y B.b) bg K U le_rfl) ∧
      U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] F :=
  (h.jetted hg).target hg

end Hilbert16.Insertion.StateGraph

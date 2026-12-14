module

public import Hilbert16.Flags.Intrinsic.GateOrder

@[expose] public section

/-! Simultaneous late anchor and order controls. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.PanelGate
variable {α : Type} {l : Filter α}

theorem gate_with_order {Q : ℝ → ℝ → ℝ → Set α → ℕ → Prop}
    (h : ∀ B p,2 ≤ p → ∀ᶠ A in atTop,∃ V ∈ l,∃ d,Q A B p V d) :
    ∀ᶠ g : PanelGate l in atTop,∀ A B p d k,2 ≤ p → g.Enables A B p d k →
      ∃ V ∈ l,g.anchors A B p ⊆ V ∧ ∃ u ≤ k,Q A B p V u := by
  obtain ⟨a,ha⟩ := (gate_with_anchors h).exists
  have hz (B p : ℝ) (hp : 2 ≤ p) : ∀ᶠ A in atTop,∀ᶠ d : ℕ in atTop,∀ᶠ k : ℕ in atTop,
      ∃ V ∈ l,a.anchors A B p ⊆ V ∧ ∃ u ≤ k,Q A B p V u := by
    filter_upwards [eventually_ge_atTop (a.width B p)] with A hA
    obtain ⟨V,hV,hv,u,hu⟩ := ha A B p hp hA
    exact .of_forall fun _ => (eventually_ge_atTop u).mono fun _ hk => ⟨V,hV,hv,u,hk,hu⟩
  filter_upwards [gate_of_late (l:=l) hz,eventually_ge_atTop a] with g hg h A B p d k hp he
  obtain ⟨V,hV,hv,hu⟩ := hg A B p d k hp he
  exact ⟨V,hV,(h.2.2.2 _ _ _).trans hv,hu⟩

theorem restores : ∀ᶠ t : PanelGate l in atTop,∀ A B p d k,2 ≤ p → t.Enables A B p d k → d ≤ k :=
  gate_of_late fun _ _ _ => .of_forall fun _ => .of_forall eventually_ge_atTop

end Hilbert16.Flags.PanelGate

module

public import Hilbert16.Flags.Intrinsic.PanelGate

@[expose] public section

/-! Cofinality of scalar thresholds in the order of
limits used to prepare a profile. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.PanelGate
variable {α : Type} {l : Filter α}

private lemma late_cut {σ : Type} [LinearOrder σ] [Nonempty σ]
    (P : Prop) (Q : σ → Prop) (h : P → ∀ᶠ x in atTop,Q x) :
    ∃ a : σ,∀ b ≥ a,P → Q b := by
  by_cases hp : P
  · obtain ⟨a,ha⟩ := eventually_atTop.mp (h hp)
    exact ⟨a,fun b hb _ => ha b hb⟩
  exact ⟨Classical.arbitrary _,fun _ _ h => (hp h).elim⟩

theorem gate_of_late {Q : ℝ → ℝ → ℝ → ℕ → ℕ → Prop}
    (h : ∀ B p,2 ≤ p → ∀ᶠ A in atTop,∀ᶠ d in atTop,∀ᶠ k in atTop,Q A B p d k) :
    ∀ᶠ g : PanelGate l in atTop,∀ A B p d k,2 ≤ p → g.Enables A B p d k → Q A B p d k := by
  choose W hW using fun B p => late_cut _ _ (h B p)
  have hd (A B p : ℝ) : ∃ s,∀ d ≥ s,2 ≤ p ∧ W B p ≤ A → ∀ᶠ k in atTop,Q A B p d k :=
    late_cut _ _ fun hu => hW B p A hu.2 hu.1
  choose N hN using hd
  have hk (A B p : ℝ) (d : ℕ) : ∃ s,∀ k ≥ s,2 ≤ p ∧ W B p ≤ A ∧ N A B p ≤ d → Q A B p d k :=
    late_cut _ _ fun hu => hN A B p d hu.2.2 ⟨hu.1,hu.2.1⟩
  choose K hK using hk
  let b : PanelGate l := ⟨W,N,K,fun _ _ _ => univ,fun _ _ _ => univ_mem⟩
  filter_upwards [eventually_ge_atTop b] with g hg A B p d k hp he
  obtain ⟨hw,hd,hk⟩ := he.weaken hg
  exact hK A B p d k hk ⟨hp,hw,hd⟩

theorem gate_with_anchors {Q : ℝ → ℝ → ℝ → Set α → Prop}
    (h : ∀ B p,2 ≤ p → ∀ᶠ A in atTop,∃ V ∈ l,Q A B p V) :
    ∀ᶠ g : PanelGate l in atTop,∀ A B p,2 ≤ p → g.width B p ≤ A →
      ∃ V ∈ l,g.anchors A B p ⊆ V ∧ Q A B p V := by
  choose W hW using fun B p => late_cut _ _ (h B p)
  have ha (A B p : ℝ) : ∃ V ∈ l,2 ≤ p → W B p ≤ A → Q A B p V := by
    by_cases he : 2 ≤ p ∧ W B p ≤ A
    · obtain ⟨V,hV,hv⟩ := hW B p A he.2 he.1
      exact ⟨V,hV,fun _ _ => hv⟩
    exact ⟨univ,univ_mem,fun u v => (he ⟨u,v⟩).elim⟩
  choose V hv hQ using ha
  let b : PanelGate l := ⟨W,fun _ _ _ => 0,fun _ _ _ _ => 0,V,hv⟩
  filter_upwards [eventually_ge_atTop b] with g hg A B p hp he
  exact ⟨V A B p,hv A B p,hg.2.2.2 A B p,hQ A B p hp ((hg.1 B p).trans he)⟩

end Hilbert16.Flags.PanelGate

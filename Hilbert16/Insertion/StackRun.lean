module

public import Hilbert16.Insertion.ReplayCost

@[expose] public section

/-! Induction on the ordered sequence of implicit equations. The
required input accuracy is fixed before choosing the active vertices. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace Workspace
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  {L : HitFloor} {F : W.Inputs → E} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × V}

variable (w : K.WidthRules) (d : K.Differential) (m : K.Parameters)
include w d m

theorem Stack.run (h : W.Stack F L p x) {c} (hx : Tendsto (W.trace p ∘ x) atTop (W.ranges c))
    {a : ℝ} (ha : 0 < a) : ∃ b, a ≤ b ∧ W.Executable F L p x a b := by
  induction h generalizing a with
  | start e x =>
    refine ⟨a,le_rfl,?_⟩
    intro σ hσ Y M ξ G U h he
    exact h.start e he
  | solve A t p x _ u q hq hv hr ih =>
    change Tendsto (W.trace p ∘ A.plan t ∘ x) _ _ at hx
    obtain ⟨r,hp⟩ := factor_cost hx hq hv
    have hg : a ≤ a + r := le_add_of_nonneg_right (Nat.cast_nonneg r)
    obtain ⟨b,hb,hj⟩ := ih hx (ha.trans_le hg)
    refine ⟨b,hg.trans hb,?_⟩
    intro σ hσ Y M ξ G U h he
    have h₁ : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ A.plan t ∘ (x ∘ σ) := he
    obtain ⟨s⟩ := hj hσ h h₁
    have h₂ : IntervalPower (L.pull hσ) r (W.factor q ∘ M.project ∘ ξ) := by
      filter_upwards [hσ.eventually hp,h₁] with i hi he
      change _ ≤ W.factor q ((M.project ∘ ξ) i) ∧ W.factor q ((M.project ∘ ξ) i) ≤ _
      rw [he]
      exact hi
    have h₃ := s.step (x := x ∘ σ) h₁ (hr.pull hσ) w d m (h.weaken hb) hq h₂ (lt_add_of_pos_left _ ha)
    rwa [add_sub_cancel_right] at h₃
  | @germ _ _ _ _ p q x y _ he hy ih =>
    have he' : W.trace p ∘ x =ᶠ[atTop] W.trace q ∘ y := by
      filter_upwards [he,hy] with i hi hu
      simp only [comp_apply,← hu]
      exact Prod.ext rfl hi.eq_of_nhds
    obtain ⟨b,hb,hj⟩ := ih (hx.congr' he'.symm) ha
    refine ⟨b,hb,?_⟩
    intro σ hσ Y M ξ G U h hv
    have ht : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ x ∘ σ := hv.trans (hσ.eventually he'.symm)
    obtain ⟨s⟩ := hj hσ h ht
    exact s.germ ht (hσ.eventually he) (hσ.eventually hy)
end Workspace

end Hilbert16.Insertion

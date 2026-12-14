module

public import Hilbert16.Insertion.StackLift
public import Hilbert16.Insertion.StackPre

@[expose] public section

/-! The order of all earlier scalar solves is preserved when an
independent slot or parameter is added after the last solve. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V H E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
variable {β : Type} {D' : System β} (Z : Workspace B D')

namespace Workspace
variable {W Z} (M : W.Extra Z H) {F : W.Inputs → E} {L : HitFloor}
    {p : X D.f × V → W.Ord} {x : ℕ → X D.f × V}

theorem Stack.lift (h : W.Stack F L p x) {z : ℕ → X D'.f × (V × H)} (hz : M.prev V ∘ z =ᶠ[atTop] x) :
    Z.Stack (F ∘ M.pref.drop) L (M.push p) z := by
  induction h with
  | start e _ => exact .start ((e.prodCongr (ContinuousLinearEquiv.refl ℝ H)).trans M.block.symm) z
  | @solve V T _ _ _ _ _ _ A t p x hp u a ha hv hr ih =>
    let A' := A.extend H
    let s := t ∘ M.prev T
    have he : M.prev V ∘ A'.plan s ∘ z =ᶠ[atTop] A.plan t ∘ x := by
      rw [← comp_assoc,M.commute,comp_assoc]
      exact hz.fun_comp _
    obtain ⟨b,hb,hg⟩ := M.pref.factor ha
    have hs : Z.factor b ∘ Z.trace (M.push p) = W.factor a ∘ W.trace p ∘ M.prev V := by
      rw [← hg]
      exact funext fun w => congrArg _ (M.square p w)
    have hy : L.Visible (Z.factor b ∘ Z.trace (M.push p) ∘ A'.plan s ∘ z) := by
      rw [← comp_assoc (Z.factor b),hs]
      exact hv.congr (he.symm.fun_comp (W.factor a ∘ W.trace p))
    have hu : Z.row (F ∘ M.pref.drop) u b ∘ Z.trace (M.push p) = (W.row F u a ∘ W.trace p) ∘ M.prev V := by
      funext w
      exact congrArg₂ (· / ·) (congrArg (u ∘ F) (M.square p w)) (congrFun hs w)
    rw [M.plans]
    refine Stack.solve A' s (M.push p) z (ih he) u b hb hy ?_
    rw [hu]
    exact hr.pre (M.prev V) (M.prev T) hz (M.commute A t) (M.turn A)
  | @germ V _ _ _ p q x y _ he hy ih =>
    have ht := hz.trans hy.symm
    refine (ih ht).germ ?_ .rfl
    filter_upwards [ht,he] with i ht he
    change M.prev V (z i) = x i at ht
    rw [← ht] at he
    filter_upwards [((M.prev V).continuous.tendsto _).eventually he] with w hw
    exact congrArg (fun y => M.block.symm (y,w.2.2)) hw

end Workspace

end Hilbert16.Insertion

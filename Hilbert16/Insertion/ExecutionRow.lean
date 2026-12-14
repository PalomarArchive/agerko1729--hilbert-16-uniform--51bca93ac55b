module

public import Hilbert16.Insertion.Execution
public import Hilbert16.Insertion.StackPre

@[expose] public section

/-! The derivative and unit estimates required for the displaced row
are inherited from the ideal solve on the earlier graph. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

namespace Workspace.Setup
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  (M : W.Setup Y) (N : HitFloor) (ξ : ℕ → Y.points) (F : W.Inputs → E) (G : Y.points → E) (U : Y.fields)

variable {M N ξ F G U} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × T} {b : ℝ}
  {A : Split V T} {t : X D.f × T → ℝ} (s : M.Execution N ξ G U p (A.plan t ∘ x) b)
  {a : Exponent (D.n+1)} {u : E →L[ℝ] ℝ}
  (hx : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ A.plan t ∘ x)
  (hr : A.Regular x (W.row F u a ∘ W.trace p) t)
namespace Execution

abbrev stage := s.Q.axis A
abbrev target := s.Q.below A x ξ
abbrev point := s.Q.shadow (A.plan t ∘ x) ξ
abbrev timeRef := t ∘ s.Q.part A
abbrev ideal (F : W.Inputs → E) (u : E →L[ℝ] ℝ) (a : Exponent (D.n+1)) :=
  W.row F u a ∘ M.project ∘ s.Q.ref p

include hx in
theorem aligned_stage : s.stage.plan s.timeRef ∘ s.target =ᶠ[atTop] s.point :=
  s.Q.shadow_plan A x ξ t (hx.mono fun _ h => congrArg Prod.fst h)

variable [FiniteDimensional ℝ V]
include hx hr in
theorem regular : (Split.of s.stage).Regular s.target (s.ideal F u a) s.timeRef := by
  have h := hr.pre (C := Split.of s.stage) s.Q.param (s.Q.part A)
    (s.Q.read_below A x ξ (hx.mono fun _ h => congrArg Prod.fst h)) (s.Q.commute A t) (s.Q.turn A)
  unfold ideal
  rw [s.Q.proj_ref]
  exact h

include hx hr in
theorem core : Core (map s.point atTop) (s.ideal F u a) := by
  rw [← map_congr (s.aligned_stage hx)]
  exact (s.regular hx hr).core

variable (h : M.Matches N ξ F G U b) (ha : 0 ≤ a) {q : ℕ}
  (hpow : IntervalPower N q (W.factor a ∘ M.project ∘ ξ)) (hq : (q:ℝ) < b)
include hx hr h ha hpow hq

theorem matched_row : ∃ g ∈ U, Divisor Y.chart N g ∧
    ∀ k, Implicit.Jets atTop (clock N) (b-q) s.point s.Q.Z.box.atHit k
      (s.ideal F u a) (((u ∘ G)/g) ∘ s.Q.forward) := by
  have hv : N.Visible (W.factor a ∘ M.project ∘ ξ) :=
    ⟨q,1,one_pos,hpow.mono fun i hi => (one_mul _).le.trans (hi.1.trans (le_abs_self _))⟩
  obtain ⟨hd,g,hg,hd',hp⟩ := h.weight a ha hv
  refine ⟨g,hg,hd',fun k => ?_⟩
  have he := s.pull le_rfl (h.num u k)
  have ht := s.pull le_rfl (hp k)
  have hc : IntervalPower N q (((W.factor a ∘ M.project) ∘ s.Q.ref p) ∘ s.point) := by
    filter_upwards [hpow,s.Q.aligned p _ ξ hx] with i hi h
    change N.r i^q ≤ (W.factor a ∘ M.project) ((s.Q.ref p ∘ s.point) i) ∧ (W.factor a ∘ M.project) ((s.Q.ref p ∘ s.point) i) ≤ 1
    rw [h]; exact hi
  exact normalized_jets hq hc (s.dampens ((Nat.cast_nonneg q).trans hq.le) (hd k))
    ((s.core hx hr).rate tendsto_map (time N)) he ht

end Execution
end Workspace.Setup

end Hilbert16.Insertion

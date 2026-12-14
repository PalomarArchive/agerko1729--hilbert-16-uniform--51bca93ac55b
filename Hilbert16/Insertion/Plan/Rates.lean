module

public import Hilbert16.Insertion.Plan.Program

@[expose] public section

/-! Jet control of the width, height and omitted-row correction on the augmented chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)

theorem roots : BoundedRoots E.Y.box.ranges E.size :=
  E.S.roots.along (.linear E.param.old) E.param.goes

theorem sharp : Sharp atTop (clock E.N) 1 (E.size ∘ E.Y.box.atHit) := by
  have h := Floor.sharp_clock E.N
  refine ⟨.of_forall fun _ => (E.S.pos _).ne',h.rate.congr E.width.symm,h.inverse.congr ?_⟩
  exact E.width.symm.fun_comp Inv.inv

theorem width_rates : JetTest.Rates atTop (clock E.N) E.Y.box.atHit 1 E.size :=
  (E.roots.rates E.Y.box.hits (time E.N) E.sharp).1

theorem pivot_eq : pivot t ∘ E.y = E.S.height ∘ E.param.old := by
  rw [C.raised_pivot (input_goes v) t]
  rfl

theorem pivot_rates : JetTest.Rates atTop (clock E.N) E.Y.box.atHit 1 (pivot t ∘ E.y) := by
  rw [E.pivot_eq]
  intro j
  have ht := (E.width_rates j).bilin ((E.S.ratio_core.pre E.param.old E.param.goes).rate E.Y.box.hits (time E.N))
    (time E.N) (ContinuousLinearMap.mul ℝ ℝ)
  rw [add_zero] at ht
  apply ht.congr
  filter_upwards [(E.param.goes.comp E.Y.box.hits).eventually (eventually_bind.mp E.S.equation.symm)] with i hi
  exact E.param.old.continuous.continuousAt.eventually hi

theorem power_rates (j : ℕ) : JetRate atTop (clock E.N) E.Y.box.atHit 0 j (k:ℝ) (E.size^k) := by
  simpa only [mul_one] using Reexpansion.power (time E.N) (E.width_rates j) k

theorem error (u : s.E →L[ℝ] ℝ) (j : ℕ) :
    JetRate atTop (clock E.N) E.Y.box.atHit 0 j (k:ℝ) ((u ∘ r.value n ∘ E.y) - u ∘ E.G) := by
  rw [E.identity,sub_sub_cancel,E.loss_formula]
  let c := (E.coeff u).comp (ContinuousLinearMap.snd ℝ E.Y.box.X E.Y.box.Y)
  have hc : Core E.Y.box.ranges c := Core.clm c (((E.coeff u).continuous.tendsto E.Y.box.b).comp tendsto_snd)
  have ht := (E.power_rates j).bilin (hc.rate E.Y.box.hits (time E.N)) (time E.N) (ContinuousLinearMap.mul ℝ ℝ)
  rw [add_zero] at ht
  exact ht

theorem shift : Implicit.Rate atTop (clock E.N) k (fun i => E.z i - E.M.project (E.Y.box.atHit i)) := by
  apply (E.power_rates 0).value.of_le
  filter_upwards [E.rest_hit,E.width,E.S.index_inc.tendsto_atTop.eventually P.location] with i h₁ h₂ h₃
  change ‖input v (E.S.index i) - (E.M.project ∘ E.Y.box.atHit) i‖ ≤ ‖(E.size ∘ E.Y.box.atHit) i ^ k‖
  rw [h₁,h₂,norm_sub_rev,Real.norm_eq_abs]
  exact h₃.trans (le_abs_self _)

end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre

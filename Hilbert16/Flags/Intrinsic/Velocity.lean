module

public import Hilbert16.Flags.Intrinsic.Trial

@[expose] public section

/-! The restored scalar coordinate has the same first derivative
as the original axis before solving. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Elimination Flags
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma Affine.velocity {a : X → Y} (h : Affine a) (q v : X) :
    fderiv ℝ a q v = a v - a 0 := by
  obtain ⟨p,c,hp⟩ := h
  rw [funext hp,(p.hasFDerivAt.add_const c).fderiv]
  simp

namespace Enlarges
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {A : B.Axis} {u : A.rest.Scalar} {H : StateGraph D A.rest}
  {I : StateGraph E J} (V : H.Enlarges I) {K : B.Scalar}
local notation "Q" => Parameter.box (parameter A) J

lemma trial_speed (x : (Q).X × (Q).Y) : fderiv ℝ V.trial x (0,0,1) = (0,A.dir) := by
  rw [V.trial_linear.velocity]
  change (V.first 0,A.origin+A.e (V.second 0,1)) - (V.first 0,A.origin+A.e (V.second 0,0)) = (0,A.e (0,1))
  apply Prod.ext
  · exact sub_self _
  change A.origin+A.e (V.second 0,1) - (A.origin+A.e (V.second 0,0)) = A.e (0,1)
  rw [add_sub_add_left_eq_sub,← map_sub]
  simp

lemma trial_simple (k : A.RootGraph K u) (hK : ∀ᶠ x in B.ranges,AnalyticAt ℝ K x) :
    ∃ c : ℝ,c ≠ 0 ∧ Tendsto (Scales.diff (K ∘ V.trial) (0,0,1)) (Q).ranges (𝓝 c) := by
  obtain ⟨c,hc,h⟩ := k.derivative_limit hK
  refine ⟨c,hc,((h.mono_left B.ranges_le_nearby).comp V.trial_goes).congr' ?_⟩
  filter_upwards [V.trial_goes.eventually hK] with x hx
  simp only [comp_apply,Scales.diff,fderiv_comp x hx.differentiableAt (V.trial_linear.analytic x).differentiableAt,
    ContinuousLinearMap.comp_apply,V.trial_speed]

lemma section_goes (k : A.RootGraph K u) : Tendsto (V.sectionMap u) J.ranges (Q).ranges :=
  tendsto_fst.prodMk (tendsto_snd.prodMk_nhds (k.limit.comp V.goes))

lemma section_near (k : A.RootGraph K u) : Tendsto (V.sectionMap u) J.nearby (Q).nearby := by
  apply Box.nearby_map (V.section_goes k)
  filter_upwards [V.goes.eventually k.analytic] with x hx
  exact continuousAt_fst.prodMk (continuousAt_snd.prodMk (hx.comp (V.old_affine.analytic x)).continuousAt)

lemma Restoration.section_state (T : V.Restoration G) (h : G.Restricts u H) (k : A.RootGraph K u) :
    I.state =ᶠ[J.nearby] T.top.state ∘ V.sectionMap u := by
  filter_upwards [V.track,V.ambient.eventually h.state,(V.section_near k).eventually T.track] with x hx hg ht
  exact hx.trans ((congrArg (fun z => V.fill (x.2,z)) hg).trans ht.symm)

end Enlarges
end Hilbert16.Insertion.StateGraph

module

public import Hilbert16.Insertion.ProgramPromote
public import Hilbert16.Insertion.Nonunit

@[expose] public section

/-! Only the growing-ratio case of a vanishing centre coefficient
requires a recorded lower program in the two dominant branches. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
  (S : X.Centre F A m) (W : K.WidthRules) {L : HitFloor}
include W

set_option maxHeartbeats 700000 in
theorem finite_ratio (hw : L.Visible S.site.w) (T : S.H.W.First S.C.H) (hz : T.coeff A.rest.b = 0)
    {u : ℝ} (ht : Tendsto (fun i => S.site.size T.order i / S.site.w i) atTop (𝓝 u)) :
    Nonempty (X.Result F) := by
  let a := Scales.fraction T.order (2*m.factorial)
  have hr : Tendsto (S.H.W.monomial a ∘ A.rest.atHit) atTop (𝓝 0) := by
    have he := ht.mul (Axis.w_limit S.C)
    rw [mul_zero] at he
    exact he.congr' (hw.nonzero.mono fun _ hi => div_mul_cancel₀ _ hi)
  have hp : 0 < a := by
    rcases lt_trichotomy a 0 with h|h|h
    · exact (not_tendsto_nhds_of_tendsto_atTop ((S.H.W.large h _).comp A.rest.hits) _ hr).elim
    · rw [h,S.H.W.one] at hr
      exact (one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) hr)).elim
    exact h
  obtain ⟨P,V,hg,hs,hV⟩ := S.insert_height W hw
  refine S.dominant W V hg hs hV ?_
  let J := (P.axis A).rest
  have h₁ : Tendsto (fun i => X.graph.W.monomial a (StateGraph.embed S.C (A.rest.atHit (P.σ i))) /
      A.w F m (P.σ i)) atTop (𝓝 u) := by
    refine (ht.comp P.inc.tendsto_atTop).congr' ?_
    filter_upwards [(A.rest.hits.comp P.inc.tendsto_atTop).eventually (StateGraph.aligned S.C S.agree a)] with i hi
    exact congrArg (· / A.w F m (P.σ i)) hi
  have hu := GraphSolution.finite_ratio S.C V (W.tame X.graph X.good) (S.pivot_slope W) hp h₁
  have h₂ : Tendsto (fun z => S.C.H z / X.graph.W.monomial T.order (StateGraph.embed S.C z)) A.rest.ranges (𝓝 0) := by
    rw [← hz]
    refine T.limit.self_of_nhds.congr' ?_
    filter_upwards [StateGraph.aligned S.C S.agree T.order] with z hh
    exact congrArg (S.C.H z / ·) hh
  have hx := (h₂.comp ((P.lower_goes A).comp (J.slice_limit J.b))).mul (hu.pow (2*m.factorial))
  rw [zero_mul] at hx
  refine hx.congr' (Eventually.of_forall fun t => ?_)
  dsimp only [comp_apply]
  rw [div_pow,fraction_power _ _ (by positivity : 0 < 2*m.factorial),
    ← mul_div_assoc,div_mul_cancel₀ _ (X.graph.W.pos _ _).ne']

theorem nonunit (hw : L.Visible S.site.w) (T : S.H.W.First S.C.H) (hz : T.coeff A.rest.b = 0)
    (ht : ¬ S.site.slow T.order) : Nonempty (X.Result F) := by
  rw [Site.slow,tendsto_atTop] at ht
  obtain ⟨M,hm⟩ := not_forall.mp ht
  have he : ∃ᶠ i in atTop, S.site.size T.order i / S.site.w i ∈ Icc (-M) M :=
    (not_eventually.mp hm).mono fun _ hi => abs_le.mp (lt_of_not_ge hi).le
  obtain ⟨u,_,σ,hσ,hu⟩ := isCompact_Icc.tendsto_subseq' he
  let U := S.sub σ hσ
  let R : U.H.W.First U.C.H := ⟨T.order,T.coeff,T.analytic,T.nonzero,T.limit⟩
  obtain ⟨V⟩ := U.finite_ratio W (hw.pull hσ.tendsto_atTop) R hz hu
  exact ⟨V.of_sub⟩

end Hilbert16.Insertion.Vertex.Centre

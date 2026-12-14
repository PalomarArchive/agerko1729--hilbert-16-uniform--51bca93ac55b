module

public import Hilbert16.Insertion.FiniteRatio
public import Hilbert16.Insertion.Recursive

@[expose] public section

/-! Promotion without re-expansion when the leading monomial at the
centre is no larger than a constant times the height power on a subsequence. -/

noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination.Site
open Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)

def size (a : Exponent S.n) := S.W.monomial (Scales.fraction a (2*m.factorial)) ∘ A.rest.atHit
def slow (a : Exponent S.n) := Tendsto (fun i => |S.size a i / S.w i|) atTop atTop

end Hilbert16.Elimination.Site

namespace Hilbert16.Insertion.GraphRules.WidthRules
open Elimination Box Flags
variable {K : GraphRules} (W : K.WidthRules)
  {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
include W

set_option maxHeartbeats 800000 in
theorem nonunit_limit (hs : K.Placed S) {L : HitFloor} (hw : L.Visible S.w)
    (T : S.W.First S.C.H) (hz : T.coeff A.rest.b = 0) {u : ℝ}
    (ht : Tendsto (fun i => S.size T.order i / S.w i) atTop (𝓝 u)) :
    Nonempty (K.conditioned.Promotion S) := by
  have hr : Tendsto (S.size T.order) atTop (𝓝 0) := by
    have he := ht.mul (Axis.w_limit S.C)
    rw [mul_zero] at he
    exact he.congr' (hw.nonzero.mono fun _ hi => div_mul_cancel₀ _ hi)
  have hp : 0 < Scales.fraction T.order (2*m.factorial) := by
    rcases lt_trichotomy (Scales.fraction T.order (2*m.factorial)) 0 with h|h|h
    · exact (not_tendsto_nhds_of_tendsto_atTop ((S.W.large h _).comp A.rest.hits) _ hr).elim
    · rw [Site.size,h,S.W.one] at hr
      exact (one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) hr)).elim
    exact h
  cases hs with
  | @intro α D B G hg F hf A m C H hh hc he hT =>
    let S : Site G.chart F A m := ⟨C,_,H.W⟩
    obtain ⟨P,V,_,hV⟩ := promote C W hg hf (L := S.floor hw) .rfl
    have hv : L.Visible (G.chart.values (pivot C)) :=
      hw.congr (Eventually.of_forall fun i => (read_pivot C i).symm)
    refine GraphSolution.promotion (S := S) V W hg hf ?_ (hV.2 L hv).2
    let J := (P.axis A).rest
    let a := Scales.fraction T.order (2*m.factorial)
    have h₁ : Tendsto (fun i => G.W.monomial a (StateGraph.embed C (A.rest.atHit (P.σ i))) /
        A.w F m (P.σ i)) atTop (𝓝 u) := by
      refine (ht.comp P.inc.tendsto_atTop).congr' ?_
      filter_upwards [(A.rest.hits.comp P.inc.tendsto_atTop).eventually (StateGraph.aligned C he a)] with i hi
      exact congrArg (· / A.w F m (P.σ i)) hi
    have hb := W.slope (Signed.intro G hg (K.jet G hg hf (m-1) A.dir))
      (Box.bounded_of_limit (A.root_contact C).base)
    have hu := GraphSolution.finite_ratio C V (W.tame G hg) hb hp h₁
    have h₂ : Tendsto (fun z => C.H z / G.W.monomial T.order (StateGraph.embed C z)) A.rest.ranges (𝓝 0) := by
      rw [← hz]
      refine T.limit.self_of_nhds.congr' ?_
      filter_upwards [StateGraph.aligned C he T.order] with z hh
      exact congrArg (C.H z / ·) hh
    have hx := (h₂.comp ((P.lower_goes A).comp (J.slice_limit J.b))).mul (hu.pow (2*m.factorial))
    rw [zero_mul] at hx
    refine hx.congr' (Eventually.of_forall fun t => ?_)
    dsimp only [comp_apply]
    rw [div_pow,fraction_power _ _ (by positivity : 0 < 2*m.factorial),
      ← mul_div_assoc,div_mul_cancel₀ _ (G.W.pos _ _).ne']

theorem nonunit (hs : K.Placed S) {L : HitFloor} (hw : L.Visible S.w)
    (T : S.W.First S.C.H) (hz : T.coeff A.rest.b = 0) (ht : ¬ S.slow T.order) :
    Nonempty (K.conditioned.Promotion S) := by
  rw [Site.slow,tendsto_atTop] at ht
  obtain ⟨M,hm⟩ := not_forall.mp ht
  have he : ∃ᶠ i in atTop, S.size T.order i / S.w i ∈ Icc (-M) M :=
    (not_eventually.mp hm).mono fun _ hi => abs_le.mp (lt_of_not_ge hi).le
  obtain ⟨u,_,σ,hσ,hu⟩ := isCompact_Icc.tendsto_subseq' he
  let U := S.sub σ hσ
  let R : U.W.First U.C.H := ⟨T.order,T.coeff,T.analytic,T.nonzero,T.limit⟩
  obtain ⟨V⟩ := W.nonunit_limit U (hs.sub _ _) (hw.pull hσ.tendsto_atTop) R hz hu
  exact V.of_sub

end Hilbert16.Insertion.GraphRules.WidthRules

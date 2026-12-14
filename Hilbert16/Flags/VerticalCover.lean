module

public import Hilbert16.Flags.AxisNearby

@[expose] public section

/-! An arbitrary refinement of the lower chart lifts to a test of
the upper chart by adjoining one ordinary coordinate. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Flags Complexify
variable {α β : Type} {D : System α} {T : System β} {B E : Box}

lemma System.same_nodes {p q : Space D.f} (hx : p.1 = q.1)
    (hb : ∀ i, D.M.dep i → D.bg i p.2 = D.bg i q.2) (i : Fin (D.n+1)) :
    D.node i p = D.node i q := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : D.M.dep i
    · rw [D.dependent hi,D.dependent hi,hb _ hi]
      refine congrArg (fun u => Real.exp (u + D.bg i q.2)) (Finset.sum_congr rfl fun j _ => ?_)
      by_cases hc : D.M.coeff i j = 0
      · simp [hc]
      rw [ih j ((D.M.coeff_le_child hc).trans_lt (D.M.child_lt hi))]
    rw [D.free_node hi]
    exact congrFun hx _

namespace StateGraph
variable {G : StateGraph D B} {A : B.Axis} {H : StateGraph D A.rest}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {K : B.Scalar} {u : A.rest.Scalar}

def Projects (G : StateGraph D B) (H : StateGraph D A.rest) :=
  ∀ᶠ w in A.rest.nearby ×ˢ 𝓝 A.t, ∀ i, G.W.Z i (A.put w) = H.W.Z i w.1

lemma Linked.projects (h : G.Linked bg) (hc : A.RootGraph K u) (hw : A.Aligned G.W H.W u)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i,
      D.M.dep i → bg i (A.complexRead z) = bg i (A.complexBase z.1)) : G.Projects H := by
  have ht : Tendsto Prod.snd A.rest.nearby (𝓝 A.b) :=
    Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)
  have ha : ∀ᶠ w in A.rest.nearby ×ˢ 𝓝 A.t, ∀ i,D.M.dep i →
      (D.bg i (G.state (A.put w)) : ℂ) = bg i (A.complexBase (incline A.E w.1.2)) := by
    have hy : Tendsto (fun w : (A.rest.X × A.rest.Y) × ℝ => (incline A.E w.1.2,(w.2:ℂ)))
        (A.rest.nearby ×ˢ 𝓝 A.t) (𝓝 (incline A.E A.b,(A.t:ℂ))) :=
      (((incline A.E).continuous.tendsto _).comp (ht.comp tendsto_fst)).prodMk_nhds
        ((Complex.continuous_ofReal.tendsto _).comp tendsto_snd)
    filter_upwards [A.put_nearby.eventually h.agrees,hy.eventually hp] with w hw he i hi
    exact (hw _ hi).symm.trans ((congrArg (bg i) (A.complexRead_eq _ _).symm).trans (he _ hi))
  have hb := (tendsto_id.prodMk hc.near_limit).eventually ha
  filter_upwards [ha,tendsto_fst.eventually hb,tendsto_fst.eventually (eventually_all.mpr hw)] with w ha hb he i
  have hh (j) (hj : D.M.dep j) : D.bg j (G.state (A.put w)) = D.bg j (G.state (A.plan u w.1)) :=
    Complex.ofReal_injective ((ha j hj).trans (hb j hj).symm)
  exact (System.same_nodes (p := G.push (A.put w)) (q := G.push (A.plan u w.1)) rfl hh i.rev).trans (he i)

variable {I : StateGraph T E} {g : E.X × E.Y → A.rest.X × A.rest.Y}

def axisParameter (A : B.Axis) : Parameter := ⟨id,strictMono_id,fun _ => A.t,A.t,tendsto_const_nhds⟩

def liftAxis (A : B.Axis) (g : E.X × E.Y → A.rest.X × A.rest.Y)
    (w : ((axisParameter A).box E).X × ((axisParameter A).box E).Y) :=
  A.put (g ((axisParameter A).old E w),w.2.2)

def Projects.cover (h : G.Projects H) (R : H.chart.Cover I.chart g) :
    G.chart.Cover ((axisParameter A).graph I).chart (liftAxis A g) := by
  let P := axisParameter A
  let J := P.box E
  let p := (P.cover I).ord
  let t := extendMap J.Y (ContinuousLinearMap.snd ℝ E.Y ℝ)
  let q := fun w : ComplexSpace J.Y => (R.ord (p w),t w)
  have he : q (incline J.Y J.b) = (incline A.E A.b,(A.t:ℂ)) :=
    Prod.ext ((congrArg R.ord (P.cover I).base).trans R.base) (extendMap_eq _ _ _)
  have ha : AnalyticAt ℂ q (incline J.Y J.b) :=
    (R.analytic.comp_of_eq (P.cover I).analytic (P.cover I).base).prod (t.analyticAt _)
  have ht := (R.ambient.prodMap tendsto_id).comp (P.split_nearby E)
  refine ⟨A.put_nearby.comp ht,A.put_limit.comp ((R.goes.comp (P.goes E)).prodMk (P.values E)),
    R.index,?_,?_,A.complexRead ∘ q,(A.analytic_complexRead _).comp ha,
    (congrArg A.complexRead he).trans A.complexBase_at,?_⟩
  · intro i hi
    exact R.dep i ((H.positive_iff _).mpr ((G.positive_iff _).mp hi))
  · intro i
    filter_upwards [ht.eventually h,(P.cover I).ambient.eventually (R.scale i)] with w hw hs
    exact (hw i.rev).trans hs
  filter_upwards [(P.cover I).real,(P.cover I).ambient.eventually R.real] with w hw hr
  have he : q (incline J.Y w.2) = (incline A.E (g (P.old E w)).2,(w.2.2:ℂ)) :=
    Prod.ext ((congrArg R.ord hw).trans hr) (extendMap_eq _ _ _)
  exact (congrArg A.complexRead he).trans (A.complexRead_eq _ _)

end StateGraph
end Hilbert16.Insertion


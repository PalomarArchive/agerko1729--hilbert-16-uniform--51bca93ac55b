module

public import Hilbert16.Flags.StartLower
public import Hilbert16.Flags.OffsetScales

@[expose] public section

/-! A linked proxy obtained by freezing the distinguished
coordinate at an ordinary analytic function. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Box.GermRing
variable {α : Type} {D : System α} {B E : Box} {G : StateGraph D B}
  {A : B.Axis} {H : StateGraph D A.rest} {a : A.rest.Scalar}

lemma plan_goes (ht : Tendsto a A.rest.ranges (𝓝 A.t)) : Tendsto (A.plan a) A.rest.ranges B.ranges :=
  A.put_limit.comp (tendsto_id.prodMk ht)

lemma plan_ambient (ht : Tendsto a A.rest.nearby (𝓝 A.t)) : Tendsto (A.plan a) A.rest.nearby B.nearby :=
  A.put_nearby.comp (tendsto_id.prodMk ht)

structure Frozen (G : StateGraph D B) (H : StateGraph D A.rest) (a : A.rest.Scalar) : Prop where
  limit : Tendsto a A.rest.nearby (𝓝 A.t)
  state : H.push =ᶠ[A.rest.nearby] G.push ∘ A.plan a

theorem AffineAxis.freeze (h : G.AffineAxis A) {v : A.E → ℝ} (hv : AnalyticAt ℝ v A.b) (ht : v A.b = A.t) :
    ∃ (H : StateGraph D A.rest) (bg : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ), H.c = G.c ∧ G.Frozen H (v ∘ Prod.snd) ∧ H.Linked bg := by
  let a : A.rest.Scalar := v ∘ Prod.snd
  have ha : ∀ᶠ w in A.rest.ranges, AnalyticAt ℝ a w :=
    (tendsto_snd.eventually hv.eventually_analyticAt).mono fun _ hh => hh.comp analyticAt_snd
  have hb : Tendsto a A.rest.ranges (𝓝 A.t) := by
    rw [← ht]
    exact hv.continuousAt.tendsto.comp tendsto_snd
  have hc := Box.tendsto_nearby hb (ha.mono fun _ h => h.continuousAt)
  have he : ∀ᶠ w in A.rest.ranges, AnalyticAt ℝ (G.state ∘ A.plan a) w := by
    filter_upwards [ha,(plan_goes hb).eventually G.analytic] with w ha he
    exact he.comp ((A.analytic _).comp (analyticAt_id.prod ha))
  obtain ⟨H,hh,h₀,hu⟩ := exists_state (J := A.rest) G.free G.inputs G.total _ G.c (G.target.comp (plan_goes hb)) he
  have hr : G.Frozen H a := ⟨hc,(eventually_bind.mpr hu).mono fun w hw => Prod.ext (DFunLike.congr_fun hh w.1) hw⟩
  have hp : H.IndependentBG := by
    intro i hi
    obtain ⟨s,c,hs,he⟩ := h _ hi
    refine ⟨fun y => s y + c * v y,hs.add (analyticAt_const.mul hv),?_⟩
    filter_upwards [hr.state,(plan_ambient hc).eventually he] with w hw he
    refine (congrArg (D.bg i ∘ Prod.snd) hw).trans ?_
    have he' : A.coords (A.plan a w).2 = (w.2,a w) := coords_put _ _
    rw [he'] at he
    exact he
  obtain ⟨bg,hbg⟩ := hp.linked
  exact ⟨H,bg,h₀,hr,hbg⟩

variable {I : StateGraph D E} {bg : Fin (D.n+1) → ComplexSpace E.Y → ℂ}
  {p : E.X × E.Y → A.rest.X × A.rest.Y} {t : E.Scalar}

theorem AffineAxis.displacements (h : G.AffineAxis A) (r : G.Frozen H a) (hi : I.Linked bg)
    (hp : Tendsto p E.nearby A.rest.nearby) (he : I.push =ᶠ[E.nearby] H.push ∘ p)
    (ht : I.Increment bg (t-a ∘ p)) (i : Fin (D.n+1)) :
    I.Increment bg (G.W.Z i.rev ∘ (fun w => A.put (p w,t w)) - I.W.Z i.rev) := by
  let u := fun w => A.put (p w,t w)
  have hu : Tendsto t E.nearby (𝓝 A.t) := by
    have hs := ht.limit.add (r.limit.comp hp)
    simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using hs
  have hg := A.put_nearby.comp (hp.prodMk hu)
  have he' := (he.trans (r.state.comp_tendsto hp)).symm
  have hf : Prod.fst ∘ (G.push ∘ u) =ᶠ[E.nearby] Prod.fst ∘ I.push := he'.fun_comp Prod.fst
  have hb (j) (hj : D.M.dep j) : I.Increment bg (D.bg j ∘ Prod.snd ∘ (G.push ∘ u) - D.bg j ∘ I.state) := by
    obtain ⟨s,c,_,ha⟩ := h _ hj
    refine (ht.smul c).congr ?_
    filter_upwards [hg.eventually ha,((plan_ambient r.limit).comp hp).eventually ha,he'] with w hu hv he
    have hs := congrArg (D.bg j ∘ Prod.snd) he
    change D.bg j (G.state (A.put (p w,a (p w)))) = D.bg j (I.state w) at hs
    change c * (t w - a (p w)) = D.bg j (G.state (A.put (p w,t w))) - D.bg j (I.state w)
    simp only [comp_apply,Box.Axis.plan,coords_put] at hu hv
    rw [← hs,hu,hv]
    ring
  simpa only [W,System.W,Fin.rev_rev,comp_assoc] using hi.offsets hf hb i

end Hilbert16.Insertion.StateGraph



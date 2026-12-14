module

public import Hilbert16.Flags.Intrinsic.RootOnBlur

@[expose] public section

/-! Pullback of real analytic representatives by a regular
coordinate evaluated at zero. -/

noncomputable section
open Function Filter Metric Set Topology
namespace Hilbert16.Insertion.StateGraph.RootOnBlur
open Elimination
variable {B : Box} {P : Parameter} {F : (P.box B).Scalar} {u : B.Scalar}
  (Z : RootOnBlur P F u)

def root : B.Scalar := Prod.snd ∘ Z.chart.centre

lemma limit : Tendsto Z.root B.blurred (𝓝 P.c) :=
  Z.chart.limit.comp (tendsto_id.prodMk tendsto_const_nhds)

lemma smooth : ∀ᶠ x in B.blurred, AnalyticAt ℝ Z.root x := by
  filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually Z.chart.large] with x hx
  exact (Z.chart.box.analytic_root _ hx).comp_of_eq (analyticAt_id.prod analyticAt_const : AnalyticAt ℝ (fun w => (w,(0:ℝ))) x) rfl

lemma section_blur : Tendsto (P.sectionAt Z.root) B.blurred (P.box B).blurred :=
  (P.join_blur B).comp (tendsto_id.prodMk Z.limit)

lemma section_analytic : ∀ᶠ x in B.blurred, AnalyticAt ℝ (P.sectionAt Z.root) x :=
  Z.smooth.mono fun _ hx => analyticAt_fst.prod (analyticAt_snd.prod hx)

lemma solves : Z.field ∘ P.sectionAt Z.root =ᶠ[B.blurred] 0 :=
  ((tendsto_id.prodMk tendsto_const_nhds).eventually Z.chart.large).mono fun _ hx => Z.chart.apply_restore hx

lemma zero {k : (P.box B).Scalar} (ha : ∀ᶠ x in (P.box B).blurred,AnalyticAt ℝ k x)
    (he : k =ᶠ[(P.box B).nearby] F) : k ∘ P.sectionAt Z.root =ᶠ[B.blurred] 0 :=
  ((Box.unique_blur ha Z.analytic (he.trans Z.reads.symm)).comp_tendsto Z.section_blur).trans Z.solves

lemma unique {X : Type*} {l : Filter X} {w : X → B.X × B.Y} {v : X → ℝ}
    (hw : Tendsto w l B.blurred) (hv : Tendsto v l (𝓝 P.c))
    {k : (P.box B).Scalar} (ha : ∀ᶠ x in (P.box B).blurred,AnalyticAt ℝ k x)
    (he : k =ᶠ[(P.box B).nearby] F) (hz : ∀ᶠ x in l,k (P.join B (w x,v x)) = 0) :
    Z.root ∘ w =ᶠ[l] v := by
  have hh := Box.unique_blur Z.analytic ha (Z.reads.trans he.symm)
  filter_upwards [(hw.prodMk tendsto_const_nhds).eventually Z.chart.large,
    hv.eventually (closedBall_mem_nhds _ Z.chart.pos),
    ((P.join_blur B).comp (hw.prodMk hv)).eventually hh,hz] with x hx hv he hz
  exact congrArg Prod.snd (Z.chart.recover hx hv (he.trans hz))

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f k : (P.box B).X × (P.box B).Y → Y}

lemma pull (ha : ∀ᶠ x in (P.box B).blurred,AnalyticAt ℝ k x)
    (he : k =ᶠ[(P.box B).nearby] f) (ht : Tendsto (P.sectionAt u) B.nearby (P.box B).nearby) :
    (∀ᶠ x in B.blurred,AnalyticAt ℝ (k ∘ P.sectionAt Z.root) x) ∧
    (k ∘ P.sectionAt Z.root =ᶠ[B.nearby] f ∘ P.sectionAt u) := by
  refine ⟨((Z.section_blur.eventually ha).and Z.section_analytic).mono fun _ hx => hx.1.comp hx.2,?_⟩
  filter_upwards [Z.agrees,ht.eventually he] with x hx he
  change k (P.join B (x,Z.root x)) = _
  rw [show Z.root x = u x from hx]
  exact he

end Hilbert16.Insertion.StateGraph.RootOnBlur

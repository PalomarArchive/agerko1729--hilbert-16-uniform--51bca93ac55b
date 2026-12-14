module

public import Hilbert16.Flags.JetOperation

@[expose] public section

/-! A marked chart generates a ring from its inherited fields, its
monomials and bounded analytic substitutions. Membership in the full
ring also requires analytic representatives of every derivative. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Chart
open Box.GermRing
variable (C : Chart)

structure Contains (R : C.box.GermRing) : Prop where
  operates : R.Operates
  ordinary : ∀ {g : C.box.Y → ℝ},AnalyticAt ℝ g C.box.b → g ∘ Prod.snd ∈ R.ring
  powers : ∀ a,C.W.monomial a ∈ R.ring
  seeds : ∀ f ∈ C.W.seeds,f ∈ R.ring

def generated : C.box.GermRing where
  ring :=
    { carrier := {f | ∀ (R : C.box.GermRing),C.Contains R → f ∈ R.ring}
      zero_mem' := fun R _ => R.ring.zero_mem
      one_mem' := fun R _ => R.ring.one_mem
      add_mem' := fun hu hv R h => R.ring.add_mem (hu R h) (hv R h)
      mul_mem' := fun hu hv R h => R.ring.mul_mem (hu R h) (hv R h)
      neg_mem' := fun hu R h => R.ring.neg_mem (hu R h) }
  germ hf he R h := R.germ (hf R h) he
  constants c R _ := R.constants c

lemma generates : C.Contains C.generated where
  operates := by
    intro I _ F b s hf ht hs R h
    exact h.operates (fun i => hf i R h) ht hs
  ordinary hg R h := h.ordinary hg
  powers a R h := h.powers a
  seeds f hf R h := h.seeds f hf

variable {C} {R : C.box.GermRing}

lemma Contains.full_le (h : C.Contains R) : C.generated.full ≤ R.full :=
  fun _ hf => closed (P:=fun f => f ∈ C.generated.full)
    (fun _ hx => mem hx R h) (fun _ hx => analytic hx) (fun _ hx => partials hx) hf

lemma Contains.read (h : C.Contains R) {s : C.box.Y → ℝ} (hs : AnalyticAt ℝ s C.box.b) :
    s ∘ Prod.snd ∈ R.full := by
  let P := fun f : C.Scalar => ∃ g : C.box.Y → ℝ,AnalyticAt ℝ g C.box.b ∧ g ∘ Prod.snd =ᶠ[C.box.nearby] f
  have he : Tendsto Prod.snd C.box.nearby (𝓝 C.box.b) :=
    Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)
  refine closed (P:=P) ?_ ?_ ?_ ⟨s,hs,.rfl⟩
  · rintro _ ⟨g,hg,hf⟩
    exact R.germ (h.ordinary hg) hf
  · rintro _ ⟨g,hg,hf⟩
    refine eventually_bind.mpr ?_
    filter_upwards [(he.eventually hg.eventually_analyticAt).filter_mono C.box.ranges_le_nearby,eventually_bind.mp hf] with x hx hf
    exact ((hx.comp analyticAt_snd).congr hf).eventually_analyticAt
  rintro f ⟨g,hg,hf⟩ v
  refine ⟨Scales.diff g v.2,Scales.analytic_diff hg _,?_⟩
  have hd : fderiv ℝ (g ∘ Prod.snd) =ᶠ[C.box.nearby] fderiv ℝ f := by
    exact eventually_bind.mpr ((eventually_bind.mp hf).mono fun _ he => Filter.EventuallyEq.fderiv (𝕜:=ℝ) he)
  filter_upwards [he.eventually hg.eventually_analyticAt,hd] with x hx hd
  change fderiv ℝ g x.2 v.2 = fderiv ℝ f x v
  rw [← hd,(hx.differentiableAt.hasFDerivAt.comp x hasFDerivAt_snd).fderiv]
  rfl

end Hilbert16.Elimination.Chart

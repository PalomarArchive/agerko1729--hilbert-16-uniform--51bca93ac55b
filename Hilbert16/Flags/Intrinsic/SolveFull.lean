module

public import Hilbert16.Flags.Intrinsic.Recipe

@[expose] public section

/-! A signed inverse vertical derivative on the trial chart
suffices to differentiate the pulled fields to every order. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box.GermRing
variable {B : Box} (P : Parameter) {f : (P.box B).Scalar} {u : B.Scalar}
local notation "Z" => B.X × B.Y

lemma Parameter.diff_section {x : Z} (hu : DifferentiableAt ℝ u x)
    (hf : DifferentiableAt ℝ f (P.sectionAt u x)) (v : Z) :
    Scales.diff (f ∘ P.sectionAt u) v x =
      Scales.diff f (v.1,v.2,0) (P.sectionAt u x) +
      Scales.diff u v x * Scales.diff f (0,0,1) (P.sectionAt u x) := by
  have hv := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk hu.hasFDerivAt)
  have h := hf.hasFDerivAt.comp x hv
  rw [Scales.diff,h.fderiv]
  change fderiv ℝ f (P.sectionAt u x) (v.1,v.2,Scales.diff u v x) = _
  rw [show (v.1,v.2,Scales.diff u v x) = (v.1,v.2,0) + Scales.diff u v x • (0,0,(1:ℝ)) by simp,
    map_add,map_smul]
  rfl

namespace StateGraph
variable {α : Type} {D : System α} {G : StateGraph D B} {P} {H : StateGraph D (P.box B)}
   {K a : (P.box B).Scalar} (k : G.RealPivot P H K u)
include k

lemma RealPivot.smooth : ∀ᶠ x in B.nearby,AnalyticAt ℝ u x :=
  eventually_bind.mpr (k.analytic.mono fun _ hx => hx.eventually_analyticAt)

lemma RealPivot.diff (hk : ∀ᶠ x in (P.box B).nearby,AnalyticAt ℝ K x)
    (ha : a * Scales.diff K (0,0,1) =ᶠ[(P.box B).nearby] 1) (v : Z) :
    Scales.diff u v =ᶠ[B.nearby] (-Scales.diff K (v.1,v.2,0) * a) ∘ P.sectionAt u := by
  have hh : ∀ᶠ x in B.nearby,Scales.diff (K ∘ P.sectionAt u) v x = 0 := by
    refine eventually_bind.mpr ?_
    filter_upwards [eventually_bind.mp k.zero] with x hx
    filter_upwards [Filter.EventuallyEq.fderiv (𝕜:=ℝ) hx] with y hy
    simp [Scales.diff,hy]
  filter_upwards [hh,k.smooth,k.section_near.eventually hk,k.section_near.eventually ha] with x hh hu hk ha
  rw [P.diff_section hu.differentiableAt hk.differentiableAt v] at hh
  simp only [Pi.one_apply,Pi.mul_apply] at ha
  simp only [comp_apply,Pi.mul_apply,Pi.neg_apply]
  linear_combination a (P.sectionAt u x) * hh - Scales.diff u v x * ha

theorem RealPivot.pull_full {R : (P.box B).GermRing} {S : B.GermRing}
    (hk : K ∈ R.full) (ha : a ∈ R.full) (he : a * Scales.diff K (0,0,1) =ᶠ[(P.box B).nearby] 1)
    (hp : ∀ f ∈ R.full,f ∘ P.sectionAt u ∈ S.ring) {f} (hf : f ∈ R.full) :
    f ∘ P.sectionAt u ∈ S.full := by
  intro n
  induction n generalizing f with
  | zero =>
    refine ⟨hp f hf,?_⟩
    filter_upwards [k.smooth,k.section_near.eventually (Box.GermRing.analytic hf)] with x hu hf
    exact hf.comp (analyticAt_fst.prod (analyticAt_snd.prod hu))
  | succ n ih =>
    refine ⟨ih hf,fun v => ?_⟩
    have hu := (ih (R.full.mul_mem (R.full.neg_mem (partials hk (v.1,v.2,0))) ha)).congr
      (k.diff (Box.GermRing.analytic hk) he v).symm
    refine ((ih (partials hf (v.1,v.2,0))).add (hu.mul (ih (partials hf (0,0,1))))).congr ?_
    filter_upwards [k.smooth,k.section_near.eventually (Box.GermRing.analytic hf)] with x hu hf
    exact (P.diff_section hu.differentiableAt hf.differentiableAt v).symm

end StateGraph
end Hilbert16.Insertion

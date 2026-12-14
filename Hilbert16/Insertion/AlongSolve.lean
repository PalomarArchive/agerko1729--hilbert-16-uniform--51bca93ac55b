module

public import Hilbert16.Insertion.MatchedSolve

@[expose] public section

/-! Implicit differentiation with analyticity and uniqueness
estimates only along the reference sequence. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}

variable {B : Box} (A : B.Axis) {F G : B.Scalar} {s t : A.rest.Scalar}
  {x y : ι → A.rest.X × A.rest.Y}

structure SolvesAt (l : Filter ι) (x : ι → A.rest.X × A.rest.Y) (F : B.Scalar) (s : A.rest.Scalar) : Prop where
  root : ∀ᶠ i in l, AnalyticAt ℝ s (x i)
  eqn : ∀ᶠ i in l, F ∘ A.plan s =ᶠ[𝓝 (x i)] 0
  field : ∀ᶠ i in l, AnalyticAt ℝ F (A.plan s (x i))
  slope : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (Scales.diff F (0,A.dir) ∘ A.plan s ∘ x) l (𝓝 c)

variable {A}
theorem solves_at (h : A.RootGraph F s) (ha : ∀ᶠ z in B.ranges, AnalyticAt ℝ F z) (hx : Tendsto x l A.rest.ranges) :
    SolvesAt A l x F s := by
  obtain ⟨c,hc,ht⟩ := h.derivative_limit ha
  exact ⟨hx.eventually h.analytic,hx.eventually (eventually_bind.mp h.zero),(h.plan_goes.comp hx).eventually ha,
    c,hc,ht.comp ((h.plan_goes.comp hx).mono_right B.ranges_le_nearby)⟩

theorem SolvesAt.regular (h : SolvesAt A l x F s) (hu : Tendsto U l atTop) :
    RegularAlong l U x (A.field F) s := by
  obtain ⟨c,hc,ht⟩ := h.slope
  let D := ds (A.field F)
  let J := ContinuousLinearMap.mul ℝ ℝ c
  have hj : IsUnit J := ContinuousLinearMap.isUnit_iff_bijective.mpr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : ℝ ≃L[ℝ] ℝ).bijective
  have hd : Tendsto (D ∘ Implicit.graph s ∘ x) l (𝓝 J) := by
    refine (((ContinuousLinearMap.mul ℝ ℝ).continuous.tendsto c).comp ht).congr' ?_
    filter_upwards [h.field] with i hi
    refine ContinuousLinearMap.ext_ring ?_
    change Scales.diff F (0,A.dir) (A.plan s (x i)) * 1 = fderiv ℝ (A.field F) (x i,s (x i)) (0,1)
    change AnalyticAt ℝ F (A.put (x i,s (x i))) at hi
    rw [mul_one,Axis.field,(hi.differentiableAt.hasFDerivAt.comp _ (A.has_put _)).fderiv]
    rfl
  constructor
  · filter_upwards [h.root,h.eqn,h.field,hd.eventually (Units.isOpen.eventually_mem hj)] with i hr he hf hi
    change AnalyticAt ℝ F (A.put (x i,s (x i))) at hf
    have hh : AnalyticAt ℝ (A.field F) (x i,s (x i)) := hf.comp (A.analytic _)
    have hg : ContinuousAt (Implicit.graph s) (x i) := continuousAt_id.prodMk hr.continuousAt
    have ht : ContinuousAt D (x i,s (x i)) := hh.fderiv.continuousAt.clm_comp continuousAt_const
    filter_upwards [hr.eventually_analyticAt,eventually_eventually_nhds.mpr he,hg.eventually hh.eventually_analyticAt,
      hg.eventually (ht.eventually (Units.isOpen.eventually_mem hi))] with z hr he hf hi
    exact ⟨he,hr.differentiableAt,hf.differentiableAt,hi⟩
  have hh : ContinuousAt Ring.inverse J := by
    obtain ⟨v,hv⟩ := hj
    rw [← hv]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) v).continuousAt
  exact Rate.bounded hu ((hh.tendsto.comp hd).norm.eventually (eventually_le_nhds (lt_add_one _)))

end Hilbert16.Insertion

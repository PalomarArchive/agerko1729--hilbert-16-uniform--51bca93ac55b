module

public import Hilbert16.Insertion.Plan.SuppressedJets
public import Hilbert16.Insertion.ProgramPlan
public import Hilbert16.Reexpansion.SmallFactors

@[expose] public section

/-! Sliced bounds suffice to detect suppression of signed equations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {B D : Box}

abbrev onSlices (B : Box) := map B.slice B.slices

theorem onSlices_le (B : Box) : onSlices B ≤ B.ranges := B.slice_limit B.b

theorem change_slices (R : B.Change D) : Tendsto R.map (onSlices D) (onSlices B) := by
  apply tendsto_map'_iff.mpr
  exact (tendsto_map.comp R.approach).congr' R.onSlice.symm

theorem root_slices {A : B.Axis} {F : B.Scalar} {t : A.rest.Scalar} (ht : A.RootGraph F t) :
    Tendsto (A.plan t) (onSlices A.rest) (onSlices B) := by
  apply tendsto_map'_iff.mpr
  have hm := (ht.plan_goes.comp (A.rest.slice_limit _)).snd
  exact (tendsto_map (f:=B.slice)).comp (tendsto_fst.prodMk hm)

variable {K : GraphRules} {X : Vertex K} {L : HitFloor} {f g : X.box.Scalar}

theorem signed_slice_zero (hf : f ∈ K.algebra X.chart) (he : f =ᶠ[onSlices X.box] 0) :
    f =ᶠ[X.box.nearby] 0 := by
  rcases K.order X.graph X.good hf with h|⟨⟨H⟩⟩
  · exact h
  exfalso
  apply H.nonzero
  obtain ⟨U,hU,V,hV,hh⟩ := mem_prod_iff.mp (show ∀ᶠ z in X.box.slices, f (X.box.slice z) = 0 from he)
  filter_upwards [hV,H.limit.targets] with y hy ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [hU] with i hi
  have h0 : f (X.box.x i,y) = 0 := hh (a:=(i,y)) ⟨hi,hy⟩
  simp only [Scales.normalize,Pi.div_apply,h0,zero_div,Pi.zero_apply]

theorem Suppressed.dominate (hg : Suppressed X.chart L g) (hf : f ∈ K.algebra X.chart) {M : ℝ}
    (hu : ∀ᶠ z in onSlices X.box, |f z| ≤ M * |g z|) : Suppressed X.chart L f := by
  rcases hg with h|⟨a,ha,hm,C,hc,h⟩
  · left
    apply signed_slice_zero hf
    filter_upwards [hu,h.filter_mono ((onSlices_le _).trans X.box.ranges_le_nearby)] with z hz he
    rw [he,Pi.zero_apply,abs_zero,mul_zero] at hz
    exact abs_nonpos_iff.mp hz
  have hv : X.box.BoundedValues (X.chart.W.normalize a f) := by
    apply bounded_slice (M:=|M| * C)
    change ∀ᶠ z in onSlices X.box, |X.chart.W.normalize a f z| ≤ |M| * C
    filter_upwards [hu,h.filter_mono (onSlices_le _)] with z hu hh
    rw [Scales.normalize,Pi.div_apply,abs_div,abs_of_pos (X.chart.W.pos _ _),div_le_iff₀ (X.chart.W.pos _ _),mul_assoc]
    exact hu.trans (mul_le_mul (le_abs_self _) hh (abs_nonneg _) (abs_nonneg _))
  obtain ⟨k,_,hk⟩ := ((GraphRules.Signed.intro X.graph X.good hf).normalize a).differentiated.bounded hv
  refine .inr ⟨a,ha,hm,|k X.box.b|+1,by positivity,?_⟩
  filter_upwards [hk.values.abs.eventually_le_const (lt_add_one _)] with z hz
  rwa [Scales.normalize,Pi.div_apply,abs_div,abs_of_pos (X.chart.W.pos _ _),div_le_iff₀ (X.chart.W.pos _ _)] at hz

end Hilbert16.Insertion

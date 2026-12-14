module

public import Hilbert16.Insertion.MovingPrecision

@[expose] public section

/-! Pointwise trial widths suffice for the multiplicity comparison. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis.SectionWidth
open Insertion
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  {R : Calibrated C D} {E : D.Axis} (T : SectionWidth C E)

variable {T}

theorem on_trials {p : ℕ × D.Y → Prop} (h : ∀ᶠ q in D.slices, p q) :
    ∀ᶠ v in 𝓝 E.t, ∀ᶠ i in atTop, p (i,E.read (E.y i,v)) := by
  obtain ⟨U,hU,W,hW,he⟩ := mem_prod_iff.mp h
  have hc : Continuous E.read := continuous_const.add E.e.continuous
  have hv : Tendsto (fun v => E.read (E.b,v)) (𝓝 E.t) (𝓝 D.b) := by
    rw [← E.read_coords D.b]
    exact (hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [hv.eventually (eventually_eventually_nhds.mpr hW)] with v hv
  have ht : Tendsto (fun i => E.read (E.y i,v)) atTop (𝓝 (E.read (E.b,v))) :=
    (hc.tendsto _).comp (E.rest.hy.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hU,ht.eventually hv] with i hi hj
  exact he (a := (i,E.read (E.y i,v))) ⟨hi,hj⟩

namespace Precision
variable (h : T.Precision R) (hr : R.Range) (hf : BoundedSlope B.ranges F) (hd : BoundedSlope B.ranges (pivot C))
include h hr hf hd

theorem bounded : D.BoundedValues R.field := by
  obtain ⟨M,he⟩ := h.numerator hr hf hd
  have h₁ := scaled_error he (by omega : m < 2*m.factorial+m+1)
    (T.small.comp E.horizontal_limit) (E.horizontal_limit.eventually T.unit)
  obtain ⟨N,hn⟩ := T.bounded
  obtain ⟨K,hk⟩ := perturbed_bound h.relative h₁ hn
  exact bounded_slice hk

theorem reference : Nonempty (R.Reference E) := by
  have ht : Tendsto (fun i => (i,E.y i)) atTop (atTop ×ˢ 𝓝 E.b) := tendsto_id.prodMk E.rest.hy
  have hu := ht.eventually T.unit
  have hw := T.small.comp ht
  refine ⟨⟨_,_,_,_,T.positive,T.large.comp ht,hw,ht.eventually T.mass,?_,?_⟩⟩
  · filter_upwards [on_trials (E := E) h.scale] with v hv
    simp only [size,horizontal,coords_read] at hv
    exact scaled_width hv hw hu
  obtain ⟨M,he⟩ := h.numerator hr hf hd
  filter_upwards [on_trials (E := E) he] with v hv
  simp only [SectionWidth.numerator,size,horizontal,height,coords_read] at hv
  exact scaled_error hv (by omega : m < 2*m.factorial+m+1) hw hu

end Precision
end Hilbert16.Elimination.Box.Axis.SectionWidth

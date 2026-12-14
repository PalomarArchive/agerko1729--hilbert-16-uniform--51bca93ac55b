module

public import Hilbert16.Insertion.First.Choice
public import Hilbert16.Insertion.Bounded
public import Hilbert16.Insertion.Lower
public import Hilbert16.Insertion.UnitCentre

@[expose] public section

/-! The trial scale remains visible at every floor seeing
the original equation, including floors chosen afterwards. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)

variable {J L : HitFloor}

theorem height_of_visible (hn : ∀ᶠ i in atTop,C.site.w i ≠ 0)
    (hm : Tendsto (fun i => C.site.mass i / C.site.w i^(2*m.factorial)) atTop (𝓝 0))
    (hv : J.Visible (X.chart.values F)) : J.Visible C.site.w := by
  have hu : Tendsto (fun i => C.site.w i / C.site.w i) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hn.mono fun _ hi => (div_self hi).symm)
  have ht := C.site.along.dominant hu hm
  rw [C.site.along_field] at ht
  have he : J.Visible (fun i => C.site.w i ^ m) :=
    hv.factor (Floor.moderate_of_limit ht) (hn.mono fun _ hi => (div_mul_cancel₀ _ (pow_ne_zero _ hi)).symm)
  exact he.of_pow (by have := C.C.order; omega) (A.w_limit C.C)

theorem narrow_cost (hw : L.Visible C.site.w) (hm : (C.site.floor hw).Negligible C.site.mass)
    (hv : J.Visible (X.chart.values F)) : J.Visible (C.site.floor hw).r :=
  C.site.visible_floor (C.height_of_visible hw.nonzero (hm.div ((C.site.floor_w hw).pow _)).zero hv)

namespace Image
variable {C} (I : C.Image)

theorem escaped_cost (hw : L.Visible C.site.w) (h : I.lift.Escapes) (hv : J.Visible (X.chart.values F)) :
    (J.pull I.lift.inc.tendsto_atTop).Visible ((C.site.floor hw).r ∘ I.lift.σ) := by
  let P := C.sub I.lift.σ I.lift.inc
  have he := P.height_of_visible (I.lift.inc.tendsto_atTop.eventually hw.nonzero) (I.lift.escapes_mass h)
    (hv.pull I.lift.inc.tendsto_atTop)
  exact P.site.visible_floor he

variable (V : I.lift.BoundedLift)

def tolerance : HitFloor := ⟨I.lift.widths ∘ V.φ,Eventually.of_forall fun _ => I.lift.width_pos _,
  (I.lift.small.comp I.Y.box.hits).comp V.inc.tendsto_atTop⟩

theorem bounded_cost (hu : ∃ H : HitFloor,H.Visible C.site.mass)
    (hv : J.Visible C.site.mass ∨ J.Visible (X.chart.values F)) :
    (J.pull (I.lift.inc.comp V.inc).tendsto_atTop).Visible (I.tolerance V).r := by
  rcases hv with hm|hf
  · exact (I.lift.width_visible hm).pull V.inc.tendsto_atTop
  exact Product.field_cost I.data V (Lower.localChart I.data hu C.placed) hf

theorem bounded_inherited (hu : ∃ H : HitFloor,H.Visible C.site.mass) :
    (I.tolerance V).Visible ((Lower.massFloor hu).r ∘ I.lift.σ ∘ V.φ) := by
  have hr := Lower.reads_mass I.data hu V.inc.tendsto_atTop (I.tolerance V).visible_r
  change (I.tolerance V).Visible ((Lower.massFloor hu).r ∘ I.result.R.σ ∘ V.φ) at hr
  rwa [← I.index] at hr

theorem bounded_height : ∀ᶠ i in atTop, |I.lift.heights (V.φ i)| ≤ (|V.u|+1) * (I.tolerance V).r i := by
  filter_upwards [V.lim.abs.eventually_le_const (lt_add_one _)] with i hi
  have hp := I.lift.width_pos (I.Y.box.atHit (V.φ i))
  change |I.lift.heights (V.φ i) / I.lift.width (I.Y.box.atHit (V.φ i))| ≤ _ at hi
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hi
  exact hi

end Image
end Vertex.Centre
end Hilbert16.Insertion


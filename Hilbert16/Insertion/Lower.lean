module

public import Hilbert16.Insertion.Recursive
public import Hilbert16.Insertion.Stretch

@[expose] public section

/-! Conditioning of a lower answer relative to its own width, including
subsequences at floors which need not see the original mass everywhere. -/

noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {K : GraphRules}

theorem GraphRules.Signed.weight {f : B.Scalar} (h : K.Signed B f) (a : Exponent B.n) :
    K.Signed B (B.W.monomial a) := by
  cases h with
  | intro G hg _ => exact .intro G hg (K.weight hg a)

namespace Lower
variable (I : K.conditioned.Image S) (h : ∃ L : HitFloor, L.Visible S.mass)

def massFloor : HitFloor := ⟨fun i => |S.mass i|,h.choose_spec.nonzero.mono fun _ hi => abs_pos.mpr hi,
  by simpa only [abs_zero] using (show Tendsto S.mass atTop (𝓝 0) from S.C.mass_limit.comp A.rest.hits).abs⟩

theorem visible : (massFloor h).Visible S.mass := ⟨1,1,one_pos,Eventually.of_forall fun _ => by simp [massFloor]⟩

theorem conditioned : Conditioned I.R (massFloor h) := (I.valid.2 _ (visible h)).1

include h in
theorem signed (hs : K.Placed S) : K.Signed I.D I.chart.width := by
  have hg := (I.valid.2 _ (visible h)).2 (K.mass Conditioned.records S hs).1
  obtain ⟨a,ha⟩ := I.width
  rw [ha]
  exact hg.weight a

include h in
theorem localChart (hs : K.Placed S) : I.chart.LocalChart := by
  have he := (signed I h hs).differentiated.analytic
  constructor
  · rw [I.forward]; exact I.R.cont.and ((I.D.box.hits.eventually he).mono fun _ ht => ht.continuousAt)
  rw [I.forward]; exact I.R.unique

variable {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {U : HitFloor}
  (hv : U.Visible (I.chart.widths ∘ σ))
include hv hσ

theorem reads_mass : U.Visible ((massFloor h).r ∘ I.R.σ ∘ σ) := by
  have he := (Floor.visible_of_limit (D := U) (I.chart.unit_ratio.comp hσ) I.chart.positive.ne').mul
    (hv.pow (2*m.factorial))
  refine he.of_le (Eventually.of_forall fun i => ?_)
  have hn : I.chart.widths (σ i) ≠ 0 := (I.chart.width_pos _).ne'
  change ‖S.mass (I.chart.σ (σ i)) / I.chart.widths (σ i)^_ * I.chart.widths (σ i)^_‖ ≤ ‖|S.mass (I.R.σ (σ i))|‖
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn),I.index,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]

include h hσ in
theorem inverse_bound : Controls U (fderiv ℝ I.chart.forward ∘ I.D.box.atHit ∘ σ)
    (fun _ => ContinuousLinearMap.id ℝ _) := by
  rw [I.forward]
  exact ((conditioned I h).inverse.pull hσ).transfer (reads_mass I h hσ hv)

end Lower
end Hilbert16.Insertion

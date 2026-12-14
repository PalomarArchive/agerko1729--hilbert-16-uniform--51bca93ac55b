module

public import Hilbert16.Insertion.ScaledError
public import Hilbert16.Insertion.ShiftRoot

@[expose] public section

/-! Compare inputs at the width of each ordinary trial,
allowing the free inputs to have been calibrated already. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis.SectionWidth
open Insertion
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  {R : Calibrated C D} {E : D.Axis} (T : SectionWidth C E)


def proposed (q : ℕ × D.Y) := (T.param (E.horizontal q), T.size q * E.height q)

theorem tends : Tendsto T.proposed D.slices (A.rest.ranges ×ˢ 𝓝 0) := by
  have ht := (T.small.comp E.horizontal_limit).mul E.height_limit
  rw [zero_mul] at ht
  exact (T.large.comp E.horizontal_limit).prodMk ht

structure Precision (R : Calibrated C D) : Prop where
  free : ∀ᶠ q in D.slices, (R.inputs q).1.1 = (T.proposed q).1.1
  location : ∀ᶠ q in D.slices, ‖R.inputs q - T.proposed q‖ ≤ |T.size q|^(2*m.factorial+m+1)
  scale : ∀ᶠ q in D.slices, |R.width (D.slice q) - T.size q| ≤ |T.size q|^2

namespace Precision
variable {T} (h : T.Precision R)
include h

theorem error : Tendsto (fun q => R.inputs q - T.proposed q) D.slices (𝓝 0) := by
  apply squeeze_zero_norm' h.location
  simpa only [slices,size,abs_zero,zero_pow (by omega : 2*m.factorial+m+1 ≠ 0),comp_apply] using
    (T.small.comp E.horizontal_limit).abs.pow (2*m.factorial+m+1)

theorem range (hd : D.dim ≤ B.dim) (hx : ∀ᶠ q in D.slices, (R.inputs q).1.1 = B.x (R.σ q.1)) :
    R.Range := by
  have h₀ : Tendsto (fun q => (R.inputs q).1.2 - (T.proposed q).1.2) D.slices (𝓝 0) :=
    (continuous_fst.snd.tendsto 0).comp h.error
  have h₁ : Tendsto (fun q => (R.inputs q).2 - (T.proposed q).2) D.slices (𝓝 0) :=
    (continuous_snd.tendsto 0).comp h.error
  refine ⟨hd,hx,?_,?_⟩
  · simpa only [comp_apply,sub_add_cancel,zero_add] using h₀.add (tendsto_snd.comp (tendsto_fst.comp T.tends))
  simpa only [comp_apply,sub_add_cancel,zero_add] using h₁.add (tendsto_snd.comp T.tends)

theorem relative : Tendsto (fun q => R.width (D.slice q) / T.size q) D.slices (𝓝 1) :=
  scaled_width h.scale (T.small.comp E.horizontal_limit) (E.horizontal_limit.eventually T.unit)

theorem small : Tendsto (R.width ∘ D.slice) D.slices (𝓝 0) := by
  have ht := h.relative.mul (T.small.comp E.horizontal_limit)
  rw [mul_zero] at ht
  exact ht.congr' ((E.horizontal_limit.eventually T.unit).mono fun _ hi => div_mul_cancel₀ _ hi)

variable (hr : R.Range)
include hr

theorem estimate {f : (B.X × A.E) × ℝ → ℝ} (hf : BoundedSlope (A.rest.ranges ×ˢ 𝓝 0) f) :
    ∃ M, ∀ᶠ q in D.slices, |f (R.inputs q) - f (T.proposed q)| ≤ M * |T.size q|^(2*m.factorial+m+1) := by
  obtain ⟨M,hM,U,hU,hb⟩ := hf.horizontal_pair
  refine ⟨M,?_⟩
  filter_upwards [hr.large.eventually hU,T.tends.eventually hU,h.free,h.location] with q hq hp hx he
  exact (hb _ hq _ hp hx).trans (mul_le_mul_of_nonneg_left he hM)

theorem numerator (hf : BoundedSlope B.ranges F) (hd : BoundedSlope B.ranges (pivot C)) :
    ∃ M, ∀ᶠ q in D.slices,
      |F (R.project (D.slice q)) - T.numerator q| ≤ M * |T.size q|^(2*m.factorial+m+1) :=
  h.estimate hr (hf.comp (realize_slope C hd) (realize_limit C))

theorem mass (hf : BoundedSlope A.rest.ranges C.H) {c : ℝ}
    (hc : Tendsto (fun q => C.H (T.param q) / T.width q^(2*m.factorial)) (atTop ×ˢ 𝓝 E.b) (𝓝 c)) :
    Tendsto (fun q => C.H (R.inputs q).1 / R.width (D.slice q)^(2*m.factorial)) D.slices (𝓝 c) := by
  obtain ⟨M,hM⟩ := h.estimate hr (hf.comp (BoundedSlope.linear (ContinuousLinearMap.fst ℝ _ ℝ)) tendsto_fst)
  have hn := E.horizontal_limit.eventually T.unit
  exact scaled_mass hn h.relative (hc.comp E.horizontal_limit)
    (scaled_error hM (by omega : 2*m.factorial < 2*m.factorial+m+1) (T.small.comp E.horizontal_limit) hn)

end Precision
end Hilbert16.Elimination.Box.Axis.SectionWidth

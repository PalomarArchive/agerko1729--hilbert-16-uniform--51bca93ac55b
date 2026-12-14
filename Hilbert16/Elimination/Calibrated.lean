module

public import Hilbert16.Elimination.Leading

@[expose] public section

/-!
# Exact lift through a calibrated coordinate block

The map returns the remaining inputs and the derivative
coordinate. The implicit sheet restores the transverse state.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}

/-- Local conditions on the calibrated forward map. -/
structure Calibrated (C : A.Contacts F m) (D : Box) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  forward : D.X × D.Y → (B.X × A.E) × ℝ
  width : D.Scalar
  hit : ∀ᶠ i in atTop, forward (D.atHit i) = (A.rest.atHit (σ i),A.w F m (σ i))
  continuous : ∀ᶠ i in atTop, ContinuousAt forward (D.atHit i)
  unit : ∀ᶠ i in atTop, ∀ᶠ q in 𝓝 (D.atHit i), width q ≠ 0
  unique : ∀ᶠ i in atTop, ∀ᶠ q in 𝓝 (D.atHit i), forward q = forward (D.atHit i) → q = D.atHit i

namespace Calibrated
variable (R : Calibrated C D)

def project := A.put ∘ C.chart.restore ∘ R.forward

def field (q : D.X × D.Y) : ℝ := F (R.project q) / R.width q ^ m

theorem anchor : ∀ᶠ i in atTop, R.forward (D.atHit i) ∈ C.chart.U ∧
    R.project (D.atHit i) = B.atHit (R.σ i) := by
  have he := C.chart.anchor A.rest.hits A.z_limit (w_limit C)
  filter_upwards [R.inc.tendsto_atTop.eventually he,R.hit] with i hi he
  unfold project
  simp only [comp_apply,he]
  refine ⟨hi.1,?_⟩
  rw [w,hi.2]
  exact Prod.ext rfl (A.read_coords _)

def lift : D.Lift R.field F B.atHit where
  σ := R.σ
  inc := R.inc
  proj := R.project
  hit := R.anchor.mono fun _ hi => hi.2
  cont := by
    filter_upwards [R.anchor,R.continuous] with i hi hc
    exact (A.analytic _).continuousAt.comp ((C.chart.analytic _ hi.1).continuousAt.comp hc)
  germ := by
    filter_upwards [R.anchor,R.continuous,R.unit,R.unique] with i hi hc hu he
    filter_upwards [hc.eventually (C.chart.box.openSet.eventually_mem hi.1),hu,he] with q hq hu he
    exact ⟨div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ hu)),fun _ h =>
      he (C.chart.injOn hq hi.1 (A.injective h))⟩

def trial (E : D.Axis) (v : ℝ) (i : ℕ) := E.put (E.rest.atHit i,v)

/-- Taylor comparison of the numerator and relative comparison
of the current width. The reference centre can move with i. -/
structure Reference (E : D.Axis) where
  param : ℕ → B.X × A.E
  scale : ℕ → ℝ
  lower : ℝ
  upper : ℝ
  positive : 0 < lower
  large : Tendsto param atTop A.rest.ranges
  small : Tendsto scale atTop (𝓝 0)
  mass : ∀ᶠ i in atTop, lower ≤ C.H (param i) / scale i ^ (2*m.factorial) ∧
    C.H (param i) / scale i ^ (2*m.factorial) ≤ upper
  relative : ∀ᶠ v in 𝓝 E.t, Tendsto (fun i => R.width (trial E v i) / scale i) atTop (𝓝 1)
  error : ∀ᶠ v in 𝓝 E.t, Tendsto (fun i => (F (R.project (trial E v i)) -
    A.field F (C.chart.restore (param i,scale i*v))) / scale i^m) atTop (𝓝 0)

variable {R}
def Reference.comparison {E : D.Axis} (T : R.Reference E) {g : D.Y → ℝ}
    (h : D.Converges R.field g) : Comparison C E R.field g where
  param := T.param
  width := T.scale
  lower := T.lower
  upper := T.upper
  positive := T.positive
  large := T.large
  small := T.small
  mass := T.mass
  limit := h.line E
  error := by
    filter_upwards [h.line E,T.relative,T.error] with v hv hr he
    have h₀ : Tendsto (fun i => 1 - (R.width (trial E v i) / T.scale i)^m) atTop (𝓝 (0:ℝ)) := by
      simpa only [one_pow,sub_self] using (hr.pow m).const_sub 1
    have hm := (hv.mul h₀).add he
    simp only [mul_zero,add_zero] at hm
    refine hm.congr' ?_
    filter_upwards [hr.eventually_ne one_ne_zero] with i hn
    have h₁ := (div_ne_zero_iff.mp hn).1
    have h₂ := (div_ne_zero_iff.mp hn).2
    change F (R.project (trial E v i)) / R.width (trial E v i)^m * _ + _ =
      F (R.project (trial E v i)) / R.width (trial E v i)^m - _
    rw [Contact.divided,div_pow]
    field_simp
    ring

end Calibrated
end Hilbert16.Elimination.Box.Axis

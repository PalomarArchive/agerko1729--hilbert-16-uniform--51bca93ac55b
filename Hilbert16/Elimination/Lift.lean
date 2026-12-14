module

public import Hilbert16.Elimination.Alternatives
public import Hilbert16.Elimination.Floor

@[expose] public section

/-!
# Exact hits and independent comparison points (§8.89, step 5)

The inversion used to hit the anchors can move the input points.
The comparison at a fixed transverse coordinate uses reference
inputs and does not move the ordinary centre with that coordinate.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Box

variable {X Y : Type} [TopologicalSpace X] [Zero Y]

/-- The solution germ at each hit is preserved. The fibre over the
one hit must be locally unique among solutions. -/
structure Lift (D : Box) (G : D.Scalar) (F : X → Y) (x : ℕ → X) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  proj : D.X × D.Y → X
  hit : ∀ᶠ i in atTop, proj (D.atHit i) = x (σ i)
  cont : ∀ᶠ i in atTop, ContinuousAt proj (D.atHit i)
  germ : ∀ᶠ i in atTop, ∀ᶠ q in 𝓝 (D.atHit i),
    (G q = 0 ↔ F (proj q) = 0) ∧ (G q = 0 → proj q = proj (D.atHit i) → q = D.atHit i)

theorem Lift.isolated {D : Box} {G : D.Scalar} {F : X → Y} {x : ℕ → X}
    (L : D.Lift G F x) (h : ∀ᶠ i in atTop, x i ∈ isolatedZeros F) : D.Isolated G := by
  filter_upwards [L.inc.tendsto_atTop.eventually h,L.hit,L.cont,L.germ] with i hi hx hc he
  rw [← hx] at hi
  exact Continuation.lift_isolated hc (he.self_of_nhds.1.mpr hi.1)
    (he.mono fun _ he hz => ⟨he.1.mp hz,he.2 hz⟩) hi

namespace Axis
variable {B D : Box} {F : B.Scalar} {G : D.Scalar} {g : D.Y → ℝ}
  {A : B.Axis} {E : D.Axis} {m : ℕ} {C : A.Contacts F m}

def Transverse.floor (h : Transverse C) : Floor (atTop : Filter ℕ) where
  r := fun i => |A.w F m i|
  pos := by
    obtain ⟨κ,_,h⟩ := h
    exact h.mono fun i hi => abs_pos.mpr hi.1
  zero := by simpa only [abs_zero] using (w_limit C).abs

theorem Transverse.visible (h : Transverse C) : h.floor.Visible (C.H ∘ A.rest.atHit) := by
  obtain ⟨κ,hκ,he⟩ := show Transverse C from h
  exact ⟨_,κ,hκ,he.mono fun _ hi => hi.2.trans (le_abs_self _)⟩

/-- Compare a returned field with the product rescaling from the
centre. The reference width is independent of the trial variable. -/
structure Comparison (C : A.Contacts F m) (E : D.Axis) (G : D.Scalar) (g : D.Y → ℝ) where
  param : ℕ → B.X × A.E
  width : ℕ → ℝ
  lower : ℝ
  upper : ℝ
  positive : 0 < lower
  large : Tendsto param atTop A.rest.ranges
  small : Tendsto width atTop (𝓝 0)
  mass : ∀ᶠ i in atTop, lower ≤ C.H (param i) / width i ^ (2*m.factorial) ∧
    C.H (param i) / width i ^ (2*m.factorial) ≤ upper
  limit : ∀ᶠ v in 𝓝 E.t,
    Tendsto (fun i => E.field G (E.rest.atHit i,v)) atTop (𝓝 (E.profile g v))
  error : ∀ᶠ v in 𝓝 E.t,
    Tendsto (fun i => E.field G (E.rest.atHit i,v) - C.divided (param i) (width i) v) atTop (𝓝 0)

theorem Comparison.drop (L : Comparison C E G g) : ∃ k < m, E.Order g k := by
  have h : analyticOrderAt (E.profile g) E.t < (m : ℕ∞) := by
    refine C.product_drop L.large L.small L.positive L.mass ?_
    filter_upwards [L.limit,L.error] with v hv he
    simpa only [sub_sub_cancel,sub_zero] using hv.sub he
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
  rw [← hk,ENat.natCast_lt_natCast] at h
  exact ⟨k,h,hk.symm⟩

end Axis
end Hilbert16.Elimination.Box

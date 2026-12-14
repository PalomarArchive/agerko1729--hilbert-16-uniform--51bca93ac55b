module

public import Hilbert16.Insertion.Extension
public import Hilbert16.Reexpansion.Placement

@[expose] public section

/-! The positive inserted width as a locally invertible coordinate. -/

noncomputable section
open Filter Function Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Box Reexpansion Reexpansion.External

/-- This map can increase ordinary dimension by one
when the new log has a bounded residual. -/
structure Insert (B : Box) (L : HitFloor) (D : Chart) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  dim : D.box.dim ≤ B.dim + 1
  old : D.box.X × D.box.Y → B.X × B.Y
  width : D.Scalar
  hit : ∀ᶠ i in atTop, old (D.box.atHit i) = B.atHit (σ i) ∧ width (D.box.atHit i) = L.r (σ i)
  cont : ∀ᶠ i in atTop, ContinuousAt old (D.box.atHit i) ∧ ContinuousAt width (D.box.atHit i)
  unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (D.box.atHit i), old z = old (D.box.atHit i) →
    width z = width (D.box.atHit i) → z = D.box.atHit i
  fixed : ∀ᶠ q in D.box.slices, (old (D.box.slice q)).1 = B.x (σ q.1)
  ordinary : Tendsto (fun q => (old (D.box.slice q)).2) D.box.slices (𝓝 B.b)
  mono : D.Monomial width
  pos : ∀ᶠ t in D.box.slices, 0 < width (D.box.slice t)

namespace Extension
variable {α : Type} {D : System α} {L : HitFloor} (T : Extension D (clock L))

theorem at_width : ∀ᶠ i in atTop, T.width (T.E.box.atHit i) = L.r (T.σ i) := by
  filter_upwards [T.at_log,T.inc.tendsto_atTop.eventually L.pos] with i he hp
  simp only [width,comp_apply,Pi.neg_apply,he,clock,neg_neg,Real.exp_log hp]

theorem unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (T.E.box.atHit i), T.old z = T.old (T.E.box.atHit i) →
    T.width z = T.width (T.E.box.atHit i) → z = T.E.box.atHit i := by
  filter_upwards [T.regular] with i hi
  let p := T.E.box.atHit i
  let e := (LinearEquiv.ofBijective (fderiv ℝ T.back p).toLinearMap hi).toContinuousLinearEquiv
  have h : HasStrictFDerivAt T.back (e : Space T.E.f →L[ℝ] Space D.f × ℝ) p :=
    (T.add.analytic T.E.M.valid _).hasStrictFDerivAt
  filter_upwards [h.eventually_left_inverse] with z hz he hw
  have ht : T.back z = T.back p := Prod.ext he (neg_injective (Real.exp_injective hw))
  rw [ht,h.localInverse_apply_image] at hz
  exact hz.symm

def insert : Insert D.box L T.E.chart where
  σ := T.σ
  inc := T.inc
  dim := T.count
  old := T.old
  width := T.width
  hit := T.at_width.mono fun i hi => ⟨T.hit i,hi⟩
  cont := Eventually.of_forall fun _ => ⟨T.old.continuous.continuousAt,
    ((T.add.log_spec T.E.M.valid).1 _).neg.rexp.continuousAt⟩
  unique := T.unique
  fixed := Eventually.of_forall fun q => by
    have he := congrArg Prod.fst (T.hit q.1)
    exact he
  ordinary := by
    change Tendsto (fun q : ℕ × T.E.box.Y => T.add.second q.2) _ _
    rw [← T.base]
    exact (T.add.second.continuous.tendsto _).comp tendsto_snd
  mono := T.mono
  pos := Eventually.of_forall fun _ => Real.exp_pos _

end Extension

def Placeable (B : Box) (L : HitFloor) (u : B.Scalar) : Prop :=
  ∃ D : Chart, ∃ T : Insert B L D, u = 0 ∨ D.Monomial (u ∘ T.old)

theorem placeable {α : Type} (B : System α) (L : HitFloor) (a : Flags.Exponent (B.n+1)) :
    Placeable B.box L (B.W.monomial a) := by
  obtain ⟨T⟩ := extension B (clock L)
  exact ⟨T.E.chart,T.insert,Or.inr (T.old_monomial a)⟩

end Hilbert16.Insertion

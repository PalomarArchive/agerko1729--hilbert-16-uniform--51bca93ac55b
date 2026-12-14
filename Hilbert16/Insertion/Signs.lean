module

public import Hilbert16.Insertion.Tree

@[expose] public section

/-! A subsequence with one sign and an unsigned monomial width. -/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {B : Box} {L : HitFloor} {D : Chart} (R : Insert B L D)

def Insert.sub (σ : ℕ → ℕ) (h : StrictMono σ) : Insert B L (D.sub σ h) where
  σ := R.σ ∘ σ
  inc := R.inc.comp h
  dim := R.dim
  old := R.old
  width := R.width
  hit := h.tendsto_atTop.eventually R.hit
  cont := h.tendsto_atTop.eventually R.cont
  unique := h.tendsto_atTop.eventually R.unique
  fixed := (Change.subseq _ σ h).approach.eventually R.fixed
  ordinary := R.ordinary.comp (Change.subseq _ σ h).approach
  mono := (D.compatible_sub σ h).pull R.mono
  pos := (Change.subseq _ σ h).approach.eventually R.pos

theorem Estimate.sub {u : B.Scalar} {k : ℕ} {R : Insert B L D}
    (he : Estimate R u k) (σ : ℕ → ℕ) (h : StrictMono σ) : Estimate (R.sub σ h) u k := by
  unfold Estimate at *
  exact he.comp (Change.subseq D.box σ h).approach

structure Signed (R : Insert B L D) (v : ℕ → ℝ) where
  ε : ℝ
  nz : ε ≠ 0
  eqn : ∀ᶠ i in atTop, v (R.σ i) = ε * L.r (R.σ i)

theorem Insert.sign {v : ℕ → ℝ} (h : L.r =ᶠ[atTop] (fun i => |v i|)) :
    ∃ (σ : ℕ → ℕ) (hs : StrictMono σ), Nonempty (Signed (R.sub σ hs) v) := by
  obtain ⟨σ,ε,hs,hn,he⟩ := Reexpansion.External.signed (v ∘ R.σ)
  refine ⟨σ,hs,⟨ε,hn,?_⟩⟩
  filter_upwards [he,(R.inc.comp hs).tendsto_atTop.eventually h] with i he hi
  exact he.trans (congrArg (ε * ·) hi.symm)

namespace Signed
variable {R} {v : ℕ → ℝ} (V : Signed R v)

def point (z) := (R.old z,V.ε * R.width z)

theorem hits : ∀ᶠ i in atTop, V.point (D.box.atHit i) = (B.atHit (R.σ i),v (R.σ i)) := by
  filter_upwards [R.hit,V.eqn] with i hi he
  rw [point,hi.1,hi.2,he]

theorem cont : ∀ᶠ i in atTop, ContinuousAt V.point (D.box.atHit i) :=
  R.cont.mono fun _ hi => hi.1.prodMk (continuousAt_const.mul hi.2)

theorem _root_.Hilbert16.Insertion.Insert.unit (R : Insert B L D) : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (D.box.atHit i), R.width z ≠ 0 := by
  filter_upwards [R.hit,R.inc.tendsto_atTop.eventually L.pos,R.cont] with i hi hp hc
  exact hc.2.eventually_ne (hi.2.trans_ne hp.ne')

theorem unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (D.box.atHit i), V.point z = V.point (D.box.atHit i) →
    z = D.box.atHit i :=
  R.unique.mono fun _ h => h.mono fun _ hu he =>
    hu (congrArg Prod.fst he) (mul_left_cancel₀ V.nz (congrArg Prod.snd he))

theorem height : Tendsto (fun t => (V.point (D.box.slice t)).2) D.box.slices (𝓝 0) := by
  have h := R.small.const_mul V.ε
  rw [mul_zero] at h
  exact h

theorem large : Tendsto (V.point ∘ D.box.slice) D.box.slices (B.ranges ×ˢ 𝓝 0) :=
  R.large.prodMk V.height

theorem transverse : Tendsto (fun t => (V.point (D.box.slice t)).2 / R.width (D.box.slice t))
    D.box.slices (𝓝 V.ε) :=
  tendsto_const_nhds.congr' (R.pos.mono fun _ hp => (mul_div_cancel_right₀ _ hp.ne').symm)

end Signed
end Hilbert16.Insertion

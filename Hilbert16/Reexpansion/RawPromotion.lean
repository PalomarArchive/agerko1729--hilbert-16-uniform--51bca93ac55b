module

public import Hilbert16.Reexpansion.SkeletonExit

@[expose] public section

/-!
# Dominant reference lift from a negligible centre (§8.89)

The retained independent width now replaces the missing
ordinary coordinate. Only its sign is fixed by a subsequence.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box Box.Axis

theorem signed (f : ℕ → ℝ) : ∃ (σ : ℕ → ℕ) (ε : ℝ), StrictMono σ ∧ ε ≠ 0 ∧
    ∀ᶠ i in atTop, f (σ i) = ε * |f (σ i)| := by
  by_cases h : ∀ᶠ i in atTop, 0 ≤ f i
  · exact ⟨id,1,strictMono_id,one_ne_zero,h.mono fun i hi => by simp [abs_of_nonneg hi]⟩
  obtain ⟨σ,hs,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  exact ⟨σ,-1,hs,by norm_num,Eventually.of_forall fun i => by simp [abs_of_neg (lt_of_not_ge (hh i))]⟩

variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m} {L : HitFloor}

theorem Fitted.sub {R : (external B L).Change D} {k : ℕ} (he : Fitted R F k)
    (σ : ℕ → ℕ) (hs : StrictMono σ) : Fitted (R.compose (Change.subseq _ σ hs)) F k := by
  unfold Fitted at *
  exact he.comp (Change.subseq D σ hs).approach

structure Dominant (C : A.Contacts F m) (L : HitFloor) (D : Box) where
  R : (external A.rest L).Change D
  ε : ℝ
  nz : ε ≠ 0
  sign : ∀ᶠ i in atTop, A.w F m (R.σ i) = ε * L.r (R.σ i)
  centre : Fitted R C.H (2*m.factorial)

namespace Dominant
variable (V : Dominant C L D)

def scale := width A.rest ∘ V.R.map
def point (u) := (input A.rest (V.R.map u),V.ε * V.scale u)

theorem size_eq : V.scale ∘ D.slice =ᶠ[D.slices] (sliced D (L.pull V.R.inc.tendsto_atTop)).r := size V.R

theorem continuous : ∀ᶠ i in atTop, ContinuousAt V.point (D.atHit i) ∧ ContinuousAt V.scale (D.atHit i) := by
  filter_upwards [V.R.cont] with i hi
  have hs : ContinuousAt V.scale (D.atHit i) := hi.fst.snd
  exact ⟨((input_cont _).continuousAt.comp hi).prodMk (continuousAt_const.mul hs),hs⟩

def lift : Calibrated C D where
  σ := V.R.σ
  inc := V.R.inc
  forward := V.point
  width := V.scale
  hit := by
    filter_upwards [V.R.hit,V.sign] with i hi hs
    rw [hs,point,scale,comp_apply,hi]
    rfl
  continuous := V.continuous.mono fun _ hi => hi.1
  unit := by
    filter_upwards [V.continuous,V.R.hit,V.R.inc.tendsto_atTop.eventually L.pos] with i hc he hp
    have hi : V.scale (D.atHit i) ≠ 0 := by rw [scale,comp_apply,he]; exact hp.ne'
    exact hc.2.eventually_ne hi
  unique := by
    filter_upwards [V.R.unique] with i hi
    filter_upwards [hi] with u hu he
    apply hu
    have hp : input A.rest (V.R.map u) = input A.rest (V.R.map (D.atHit i)) := congrArg Prod.fst he
    have hw : V.scale u = V.scale (D.atHit i) := mul_left_cancel₀ V.nz (congrArg Prod.snd he)
    exact (both _ _).symm.trans ((congrArg₂ (pair A.rest) hp hw).trans (both _ _))

theorem range : V.lift.Range where
  dim := by have h : D.dim ≤ A.rest.dim := V.R.dim; have := A.dim; omega
  fixed := V.R.fixed.mono fun _ he => congrArg Prod.fst he
  param := V.R.ordinary
  height := by
    have h := ((sliced D (L.pull V.R.inc.tendsto_atTop)).zero.congr' V.size_eq.symm).const_mul V.ε
    rw [mul_zero] at h
    exact h

theorem transverse : Tendsto (fun q => (V.lift.inputs q).2 / V.lift.width (D.slice q)) D.slices (𝓝 V.ε) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [V.size_eq,(sliced D (L.pull V.R.inc.tendsto_atTop)).pos] with q he hp
  exact (mul_div_cancel_right₀ _ (he.trans_ne hp.ne')).symm

theorem mass : Tendsto (fun q => C.H (V.lift.inputs q).1 / V.lift.width (D.slice q)^(2*m.factorial))
    D.slices (𝓝 0) := by
  have h := V.centre
  unfold Fitted at h
  exact h.congr' (V.size_eq.mono fun t ht => congrArg (fun v => C.H (V.point (D.slice t)).1 / v^(2*m.factorial)) ht.symm)

theorem stable : D.Stable V.lift.field := Calibrated.stable_dominant V.range V.nz V.transverse V.mass

end Dominant

end Hilbert16.Reexpansion.External

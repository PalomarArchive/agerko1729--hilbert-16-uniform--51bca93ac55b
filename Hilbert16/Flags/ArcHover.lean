module

public import Hilbert16.Flags.BandRoot

@[expose] public section

/-! Taking germs at the places in a receding family. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags
variable {β W Y : Type} [TopologicalSpace W] {m : Filter β} {z : β → W}

def hover (m : Filter β) (z : β → W) :=
  m.bind fun x => Filter.map (Prod.mk x) (𝓝 (z x))

namespace hover

theorem every {P : β × W → Prop} : (∀ᶠ p in hover m z,P p) ↔ ∀ᶠ x in m,∀ᶠ w in 𝓝 (z x),P (x,w) := by
  rw [hover,eventually_bind];rfl

theorem fst : Tendsto Prod.fst (hover m z) m := fun _ h => every.mpr (Filter.Eventually.mono h fun _ hx => .of_forall fun _ => hx)

lemma nearby [TopologicalSpace Y] {g : β → W → Y} {y : Y} (ha : ∀ᶠ x in m,ContinuousAt (g x) (z x))
    (ht : Tendsto (fun x => g x (z x)) m (𝓝 y)) : Tendsto (uncurry g) (hover m z) (𝓝 y) := by
  intro s hs
  exact every.mpr ((ha.and (ht.eventually (eventually_eventually_nhds.mpr hs))).mono fun _ h => h.1.eventually h.2)

lemma map [TopologicalSpace Y] {g : W → Y} (hg : Continuous g) :
    Tendsto (Prod.map id g) (hover m z) (hover m (g ∘ z)) := by
  intro s hs
  exact every.mpr ((every.mp hs).mono fun _ h => hg.continuousAt.eventually h)

end hover
end Hilbert16.Flags

namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y} {φ : β → ℂ → ι → ℂ}
  (ha : P.Data φ)

def Data.nearby : L.ArcCenters (hover m P.u) (B+1) y where
  a p := P.a p.1
  far := P.far.comp hover.fst
  u := Prod.snd
  lower := hover.every.mpr (P.lower.mono fun x h => eventually_ge_nhds (show -(B+1)<P.u x by linarith))
  val p := retract (φ p.1 p.2)
  near := by
    have hr : Continuous (retract (ι := ι)) := by unfold retract;fun_prop
    have hc : ∀ᶠ x in m,ContinuousAt (fun s : ℝ => retract (φ x s)) (P.u x) :=
      ha.analytic.mono fun _ h => hr.continuousAt.comp (h.continuousAt.comp continuous_ofReal.continuousAt)
    exact hover.nearby hc (P.near.congr' (ha.center.mono fun _ he => (congrArg retract he).symm))

include ha

theorem Data.localizes : ha.nearby.Data (φ ∘ Prod.fst) := by
  refine ⟨hover.every.mpr (ha.analytic.mono fun _ h => continuous_ofReal.continuousAt.eventually h.eventually_analyticAt),
    hover.every.mpr (ha.real.mono fun _ h => eventually_eventually_nhds.mpr h),
    hover.every.mpr (ha.real.mono fun _ h => h.mono fun _ he => he.symm),?_⟩
  intro j hj
  have hc : ∀ᶠ x in m,ContinuousAt (fun s : ℝ => iteratedDeriv j (φ x) (s:ℂ)) (P.u x) := by
    filter_upwards [ha.analytic] with x hx
    have hh (k : ℕ) : AnalyticAt ℂ (iteratedDeriv k (φ x)) (P.u x:ℂ) := by
      induction k with
      | zero => rw [iteratedDeriv_zero];exact hx
      | succ k ih => rw [iteratedDeriv_succ];exact ih.deriv
    exact (hh j).continuousAt.comp continuous_ofReal.continuousAt
  exact hover.nearby hc (ha.negligible j hj)

theorem Around.localizes (hr : P.Around φ) : ha.nearby.Around (φ ∘ Prod.fst) := by
  obtain ⟨r,hr,K,hK,hh⟩ := hr
  refine ⟨r/2,⟨half_pos hr.1,(half_le_self hr.1.le).trans hr.2⟩,K,hK,hover.every.mpr ?_⟩
  filter_upwards [hh] with x hx
  filter_upwards [continuous_ofReal.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hr.1))] with u hu z hz
  change dist z (u:ℂ) ≤ r/2 at hz
  exact hx z ((dist_triangle z (u:ℂ) _).trans (by linarith))

end Hilbert16.Flags.Layout.ArcCenters



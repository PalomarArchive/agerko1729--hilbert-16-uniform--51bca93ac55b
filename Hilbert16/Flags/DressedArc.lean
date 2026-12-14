module

public import Hilbert16.Flags.ActualArc

@[expose] public section

/-! Every family of real zeros with a compatible
ordinary germ produces receding real root jets. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

def RealField := ∀ᶠ x in m,∀ᶠ z : ℝ × (ι → ℝ) in 𝓝 (P.u x,P.val x),
  (P.field bg F x (z.1,lift z.2)).im = 0

structure Data : Prop where
  analytic : ∀ᶠ x in m,AnalyticAt ℂ (φ x) (P.u x)
  real : ∀ᶠ x in m,∀ᶠ z : ℝ in 𝓝 (P.u x),lift (retract (φ x z)) = φ x z
  center : ∀ᶠ x in m,φ x (P.u x) = lift (P.val x)
  negligible : ∀ k,0 < k → Tendsto (fun x => iteratedDeriv k (φ x) (P.u x:ℂ)) m (𝓝 0)

def Corrects (g : β → ℂ → ℂ) := ∀ᶠ x in m,AnalyticAt ℂ (g x) (P.u x) ∧ g x (P.u x) = 0 ∧
  (∀ᶠ z : ℝ in 𝓝 (P.u x),(g x z).im = 0) ∧
  ∀ᶠ z in 𝓝 (P.u x:ℂ),P.field bg F x (z,prolong (φ x) (lift w) (g x) z) = 0

variable {P bg w F φ} {g : β → ℂ → ℂ} {c : ℂ}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
  (ha : P.Data φ)

include hg hs hp ha in
theorem Data.correct [l.NeBot] (hz : ∀ᶠ x in m,F (P.center bg x) = 0) (hr : P.RealField bg F) :
    ∃ g,P.Corrects bg w F φ g := by
  let Q := fun x (g : ℂ → ℂ) => AnalyticAt ℂ g (P.u x) ∧ g (P.u x) = 0 ∧
    (∀ᶠ z : ℝ in 𝓝 (P.u x),(g z).im = 0) ∧
    ∀ᶠ z in 𝓝 (P.u x:ℂ),P.field bg F x (z,prolong (φ x) (lift w) g z) = 0
  have hu := (hp.speed.comp (P.test hg hs hp)).eventually_ne hp.unit
  have ht : ∀ᶠ x in m,∃ g,Q x g := by
    filter_upwards [ha.analytic,ha.real,ha.center,hz,hr,hu,P.regular hg hs hp] with x ha hr hc hz hf hu hp
    exact prolong_root ha hr hc hp.1 hz hf (hp.2.symm ▸ hu)
  exact ⟨fun x => Classical.epsilon (Q x),ht.mono fun _ h => Classical.epsilon_spec h⟩

def Corrects.arc (h : P.Corrects bg w F φ g) (ha : P.Data φ) : P.RootArc bg (lift w) F where
  path x := prolong (φ x) (lift w) (g x)
  jets j x := retract (iteratedDeriv j (φ x) (P.u x:ℂ)) + (iteratedDeriv j (g x) (P.u x:ℂ)).re • w
  ordinary j x := retract (iteratedDeriv j (φ x) (P.u x:ℂ))
  solved j x := iteratedDeriv j (g x) (P.u x:ℂ)
  regular := (ha.analytic.and h).mono fun _ ht => ht.1.add (ht.2.1.smul analyticAt_const)
  value := by
    filter_upwards [ha.center,h] with x ht hu
    simp only [prolong,ht,hu.2.1,zero_smul,add_zero]
  equation := h.mono fun _ h => h.2.2.2
  deriv j _ := by
    filter_upwards [ha.analytic,ha.real,h] with x ht hr hu
    rw [prolong_jet ht hu.1,lift_move,living_jet ht hr,recover (real_jet hu.1 hu.2.2.1 j)]
  split j _ := by
    filter_upwards [h] with x hu
    rw [lift_move,recover (real_jet hu.1 hu.2.2.1 j)]
  slow j hj := by
    have hc : Continuous (retract (ι := ι)) := by unfold retract;fun_prop
    exact hc.continuousAt.tendsto.comp (ha.negligible j hj)

end Hilbert16.Flags.Layout.ArcCenters



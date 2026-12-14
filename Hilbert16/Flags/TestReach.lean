module

public import Hilbert16.Flags.ShrinkingTest
public import Hilbert16.Flags.TargetRecovery

@[expose] public section

/-! It suffices to attain the ordinary target and the first
real jet of each dependent background. The latter can be
computed by the derivative of the ordinary background. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {P : L.TargetFamily m B (Y := Y)}

structure Reaches (P : L.TargetFamily m B (Y := Y)) (bg : Fin (n+1) → Y → ℂ) (x : β) (y v : Y) : Prop where
  target : ∀ i,L.dep i → bg i (P.ord x) = P.background x i (P.place x)
  center : ∀ i,L.dep i → bg i y = P.background x i (P.place x).re
  speed : ∀ i,L.dep i → HasDerivAt (fun t : ℝ => P.background x i t) (fderiv ℂ (bg i) y v) (P.place x).re

lemma Reaches.matches {x : β} {y v : Y} (h : P.Reaches bg x y v) {F : ℂ → Y}
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y)
    (ht : F (P.place x) = P.ord x) (hc : F (P.place x).re = y) (hd : HasDerivAt F v (↑(P.place x).re:ℂ)) :
    L.Matches (fun i => bg i ∘ F) (P.background x) (P.place x) := by
  refine ⟨fun i hi => (congrArg _ ht).trans (h.target i hi),fun i hi => (congrArg _ hc).trans (h.center i hi),?_⟩
  intro i hi
  refine ⟨_,?_,h.speed i hi⟩
  have hs := (hg i hi).differentiableAt.hasFDerivAt
  rw [← hc] at hs
  have he := (hs.comp_hasDerivAt _ hd).comp_ofReal
  rw [hc] at he
  exact he

structure CompactTests (P : L.TargetFamily m B (Y := Y)) (bg : Fin (n+1) → Y → ℂ) (K : Set Y) where
  path : β → ℂ → Y
  analytic : ∀ x z,AnalyticAt ℂ (path x) z
  real : ∀ᶠ x in m,∀ i,L.dep i → ∀ t : ℝ,(bg i (path x t)).im = 0
  control : ∃ M,∀ᶠ x in m,∀ d,L.Holo d M (fun j => bg j ∘ path x)
  confined : ∃ δ > 0,∀ᶠ x in m,∀ z : ℂ,|z.im| ≤ δ → path x z ∈ K
  same : ∀ᶠ x in m,L.Matches (fun i => bg i ∘ path x) (P.background x) (P.place x) ∧ path x (P.place x) = P.ord x

def CompactTests.attains (F : P.CompactTests bg K) : P.Attains bg K := by
  classical
  let good := fun x => ∀ i,L.dep i → ∀ t : ℝ,(bg i (F.path x t)).im = 0
  let b := fun x => if good x then (fun i => bg i ∘ F.path x) else 0
  have he : ∀ᶠ x in m,b x = (fun i => bg i ∘ F.path x) := F.real.mono fun _ hx => ite_eq_left hx
  refine ⟨b,uncurry F.path,?_,?_,?_,?_⟩
  · intro x i hi t
    by_cases hx : good x
    · rw [show b x = _ from ite_eq_left hx]
      exact hx _ hi t
    rw [show b x = 0 from ite_eq_right hx]
    rfl
  · intro d
    obtain ⟨M,hM⟩ := F.control
    exact ⟨M,(hM.and he).mono fun _ h => h.2.symm ▸ h.1 d⟩
  · obtain ⟨δ,hd,hm⟩ := F.confined
    refine ⟨δ,hd,?_⟩
    filter_upwards [hm,he] with x hx he z hz
    rw [he]
    exact ⟨hx _ hz,F.analytic _ _,fun _ _ => rfl⟩
  filter_upwards [he,F.same] with x hx he
  rw [hx]
  exact he

end Hilbert16.Flags.Layout.TargetFamily

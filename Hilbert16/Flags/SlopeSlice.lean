module

public import Hilbert16.Flags.SpanSamples
public import Hilbert16.Flags.QuadraticSlice

@[expose] public section

/-! The transverse jacobian of the trial field and its
derivative on the axis read from a signed representative. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y w : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {F : Point n (ι → ℂ) → ℂ}
  {φ : β → ℂ → ι → ℂ} {c : ℂ} {W : Filter (Point n (ι → ℂ))}
  [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.PivotProfile y bg (lift w) F c W) (ha : P.Data φ)
local notation "H" => P.equation bg w F φ
include hg hs hp ha

theorem Data.slice :
    ∀ᶠ x in m,AnalyticAt ℂ (H x) ((P.u x:ℂ),0) ∧
      DiscEstimate.slice (H x) (P.u x,0) = L.forced bg (0,lift w) F (P.center bg x) := by
  filter_upwards [P.regular hg hs hp,ha.analytic,ha.center] with x hr ha he
  let u := (P.u x:ℂ)
  let p := fun z : ℂ × ℂ => (z.1,φ x z.1+z.2 • lift w)
  have hi : AnalyticAt ℂ p (u,0) := analyticAt_fst.prod ((ha.comp_of_eq analyticAt_fst rfl).add (analyticAt_snd.smul analyticAt_const))
  have hu : p (u,0) = P.base x := by simp [p,base,u,he]
  have hv : AnalyticAt ℂ (H x) (u,0) := hr.1.comp_of_eq hi hu
  have ht := (hasDerivAt_const (0:ℂ) u).prodMk (((hasDerivAt_id' (0:ℂ)).smul_const (lift w)).const_add (φ x u))
  rw [one_smul] at ht
  have hd := hr.1.differentiableAt.hasFDerivAt
  rw [← hu] at hd
  have hh := hd.comp_hasDerivAt _ ht
  rw [hu,hr.2] at hh
  exact ⟨hv,(slice_deriv hv).unique hh⟩

theorem Data.slice_limit :
    Tendsto (fun x => DiscEstimate.slice (H x) (P.u x,0)) m (𝓝 c) :=
  (hp.speed.comp (P.test hg hs hp)).congr' ((ha.slice hg hs hp).mono fun _ h => h.2.symm)

theorem Data.mixed {V : Point n (ι → ℂ) → ℂ} (he : L.SameAxis bg y V (L.forced bg (0,lift w) F))
    (hV : ∀ᶠ p in L.interiorFilter bg (lift y),AnalyticAt ℂ V p) :
    ∀ᶠ x in m,deriv (fun z => DiscEstimate.slice (H x) (z,0)) (P.u x:ℂ) =
      deriv (L.onPath bg V (P.a x) (φ x)) (P.u x:ℂ) := by
  have hi := ha.localizes.slice hg hs hp
  filter_upwards [hover.every.mp hi,hover.every.mp (he ha.nearby),ha.real,ha.center,ha.analytic,
      P.analytic_field hg hs hV,ha.slice hg hs hp] with x hi he hr he' ha hV hH
  let g := fun z => DiscEstimate.slice (H x) (z,0)
  let v := L.onPath bg V (P.a x) (φ x)
  have hu : g ∘ ofReal =ᶠ[𝓝 (P.u x)] v ∘ ofReal := by
    filter_upwards [hi,he,hr] with u hi he hr
    change g u = V (L.jointPoint bg (P.a x) (u,φ x u))
    rw [← hr]
    exact hi.2.trans he.symm
  have hg : AnalyticAt ℂ g (P.u x:ℂ) := (analytic_slice hH.1).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hv : AnalyticAt ℂ v (P.u x:ℂ) := hV.comp_of_eq (analyticAt_id.prod ha) (Prod.ext rfl he')
  exact hg.differentiableAt.hasDerivAt.comp_ofReal.unique (hv.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq hu)

end Hilbert16.Flags.Layout.ArcCenters


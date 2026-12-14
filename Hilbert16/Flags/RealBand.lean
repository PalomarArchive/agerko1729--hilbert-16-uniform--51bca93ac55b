module

public import Hilbert16.Flags.ArcHover

@[expose] public section

/-! Identification of the implicit arc with the
pointwise real prescription as a germ. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

def equation (x : β) (z : ℂ × ℂ) := P.field bg F x (z.1,φ x z.1 + z.2 • lift w)

def branchFn (g : β → ℂ → ℂ) (x : β) (z : ℂ) := (P.move bg w F x:ℂ) + g x z

variable {P bg w F φ} {c : ℝ} {g : β → ℂ → ℂ}
omit [Fintype ι] in
lemma axis_eq {x : β} (hv : φ x (P.u x) = lift (P.val x)) :
    (fun t : ℝ => (P.equation bg w F φ x (P.u x,t)).re) = P.transverse bg w F x := by
  funext t
  simp only [equation,transverse,hv,lift_move]

omit [Fintype ι] in
lemma move_eq {x : β} (hv : φ x (P.u x) = lift (P.val x)) :
    seam (P.equation bg w F φ x) (P.u x) = P.move bg w F x := congrArg nearestZero (axis_eq hv)

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
  (ha : P.Data φ) (h : (P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g)
include hg hs hp ha h

theorem Corrects.agrees :
    ∀ᶠ x in m,Germ (P.equation bg w F φ x) (P.branchFn bg w F g x) (P.u x) := by
  let G := P.branchFn bg w F g
  let H := P.equation bg w F φ
  have hu : ∀ᶠ x in m,AnalyticAt ℂ (G x) (P.u x) ∧ G x (P.u x) = P.move bg w F x ∧
      (∀ᶠ t : ℝ in 𝓝 (P.u x),(G x t).im = 0) ∧ ∀ᶠ z in 𝓝 (P.u x:ℂ),H x (z,G x z) = 0 := by
    filter_upwards [h] with x hh
    refine ⟨analyticAt_const.add hh.1,?_,?_,?_⟩
    · change _ + g x (P.u x) = _
      rw [show g x (P.u x) = 0 from hh.2.1,add_zero]
    · filter_upwards [hh.2.2.1] with t ht
      simp only [G,branchFn,add_im,ofReal_im,ht,add_zero]
    filter_upwards [hh.2.2.2] with z hz
    simp only [H,equation,G,branchFn,add_smul,← add_assoc]
    exact hz
  let s := fun (x : β) (t : ℝ) => (G x t).re
  have ht : Tendsto (uncurry s) (hover m P.u) (𝓝 0) :=
    hover.nearby (hu.mono fun _ hu => continuous_re.continuousAt.comp (hu.1.continuousAt.comp continuous_ofReal.continuousAt))
      ((P.real_solve hg hs hp).1.congr' (hu.mono fun _ h => (congrArg re h.2.1).symm))
  let Q := ha.nearby
  have hd := (tendsto_id.prodMk ht).eventually (Q.real_solve hg hs hp).2.2
  have he : ∀ᶠ x in m,along (H x) =ᶠ[𝓝 (P.u x)] G x ∘ ofReal := by
    filter_upwards [hu,hover.every.mp hd,hover.every.mp ha.localizes.center] with x hu hd hv
    filter_upwards [hd,hv,hu.2.2.1,continuous_ofReal.continuousAt.eventually hu.2.2.2] with t hd hv hi hz
    have ht : (s x t:ℂ) = G x t := recover hi
    have h₁ : Q.transverse bg w F (x,t) (s x t) = 0 := by
      rw [← axis_eq hv]
      change (H x (t,(s x t:ℂ))).re = 0
      rw [ht,hz];rfl
    have he : s x t = seam (H x) t := (hd h₁).trans (move_eq hv).symm
    rw [along,← he]
    exact ht
  exact (hu.and he).mono fun _ hu => ⟨hu.1.1,hu.2,hu.1.2.2.2⟩

end Hilbert16.Flags.Layout.ArcCenters





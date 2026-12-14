module

public import Hilbert16.Interior.LinkDisplaced

@[expose] public section

/-! # Independent derivatives of ordinary displaced transfer germs -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {q : (Fin n → ℝ) →L[ℝ] X} {f : X → ℝ} {F : FramePoint C X → ℂ}

theorem variation (v a y : X) (w : C.box.X × C.box.Y)
    (ha : AnalyticAt ℝ f (a+y)) (hF : AnalyticAt ℂ F (eval C w y))
    (he : ∀ᶠ u in 𝓝 y, F (eval C w u) = f (a+u)) :
    lineDeriv ℂ F (eval C w y) (0,0,incline X v) = (↑(fderiv ℝ f (a+y) v):ℂ) := by
  have hk : HasFDerivAt (eval C w) ((0 : X →L[ℝ] (Fin (C.n+1) → ℂ)).prod
      ((0 : X →L[ℝ] ComplexSpace C.box.Y).prod (incline X))) y :=
    (hasFDerivAt_const (place C w).1 y).prodMk
      ((hasFDerivAt_const (place C w).2 y).prodMk (incline X).hasFDerivAt)
  have hc := (hF.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp y hk
  have ht := (ha.differentiableAt.hasFDerivAt.comp y ((hasFDerivAt_id y).const_add a))
  have hj := hc.unique ((Complex.ofRealCLM.hasFDerivAt.comp y ht).congr_of_eventuallyEq he)
  rw [hF.differentiableAt.lineDeriv_eq_fderiv]
  exact DFunLike.congr_fun hj v

theorem Displaced.diff (h : Displaced C q f) (v : X) : Displaced C q (fun x => fderiv ℝ f x v) := by
  obtain ⟨F,g,h,he⟩ := h
  refine ⟨_,_,h.line (0,0,incline X v),?_⟩
  have hh := nested_eventual ((environment (X := X) C).eventually (h.displaced tag_hol).analytic)
  filter_upwards [he,hh] with w he hh
  filter_upwards [he,hh,eventually_eventually_nhds.mpr he] with y ha hF he
  exact ⟨((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ha.1.fderiv,
    variation v (q (C.back w)) y w ha.1 hF (he.mono fun _ h => h.2)⟩

end Hilbert16.Interior.Links


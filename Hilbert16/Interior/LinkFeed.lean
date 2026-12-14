module

public import Hilbert16.Interior.LinkDecode

@[expose] public section

/-! # Feeding a bounded intermediate value into the next one-rate transfer -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {f : C.box.Scalar}
    {J : Set Y} {E : ℂ × Y → ℂ} {F : FramePoint C X → ℂ} {g : Ordinary C X → ℂ}

theorem Signal.feed (h : Signal J E) (H : Bridge.Clock C f) (v : X →L[ℝ] ℝ)
    (hf : C.layout.UniformAction (center C X) F g)
    {k : Ordinary C X × ℂ → Y} (hk : AnalyticAt ℂ k (center C X,g (center C X)))
    (hm : J ∈ 𝓝 (k (center C X,g (center C X)))) :
    ∃ b, C.layout.UniformAction (center C X) (fun x => E (action H v x,k (x.2,F x))) b := by
  obtain ⟨P,he,hr,hc,hp⟩ := h H
  let I := {y | AnalyticAt ℂ k y ∧ k y ∈ J}
  have hi : I ∈ 𝓝 (center C X,g (center C X)) := hk.eventually_analyticAt.and (hk.continuousAt.eventually hm)
  let A := P.reindex (I := I) (bg := liftBG (tags C X) ℂ) (a := extra H v ∘ Prod.fst)
    (fun i y _ => (analytic_tags i y.1).comp analyticAt_fst) (fun y _ => (analytic_extra H v y.1).comp analyticAt_fst)
    (fun _ h => h.1) (fun _ h => h.2)
  have hu : A.value = fun x => E (action H v (below x),k x.2) := by
    unfold Layout.Model.value Layout.Model.action Layout.Model.charge
    simp only [A,Layout.Model.reindex,he,hr,hc,hp,action,below]
    rfl
  have hd : C.layout.UniformAction (center C X,g (center C X)) A.value A.base := A.uniformAction hi
  rw [hu] at hd
  refine ⟨A.base ∘ graphArg g,?_⟩
  intro β l' _ f' n' H' R' hR' X' _ _ _ _ _ c' x' hc'
  exact hf.toMap.assign rfl hd R' hR' hc'

variable (C) (q : (Fin n → ℝ) →L[ℝ] X)

def Step (s : X → ℝ) :=
  ∃ F : FramePoint C X → ℂ, ∃ g : Ordinary C X → ℂ,
    C.layout.UniformAction (center C X) F g ∧
    ∀ᶠ u in near C X, F (eval C u.1 u.2) = s (arg C q u)

variable {C q} {s t : X → ℝ}

theorem Step.congr (h : Step C q s) (he : s ∘ arg C q =ᶠ[near C X] t ∘ arg C q) : Step C q t := by
  obtain ⟨F,g,h,hh⟩ := h
  exact ⟨F,g,h,(hh.and he).mono fun _ hu => hu.1.trans (congrArg Complex.ofReal hu.2)⟩

theorem Step.done (h : Step C q s) (ha : ∀ᶠ u in near C X, AnalyticAt ℝ s (arg C q u)) :
    Displaced C q s := by
  obtain ⟨F,g,h,he⟩ := h
  exact ⟨F,g,h,nested_eventual (ha.and he)⟩

theorem Step.linear (v : X →L[ℝ] ℝ) {M : ℝ} (h : ∀ᶠ i in atTop, ‖v (hits C q i)‖ ≤ M) : Step C q v := by
  obtain ⟨A⟩ := key C q v Transfer.RealForm.scalar h
  exact ⟨_,_,Flags.Layout.UniformAction.ordinary A.hol,Eventually.of_forall A.same⟩

end Hilbert16.Interior.Links

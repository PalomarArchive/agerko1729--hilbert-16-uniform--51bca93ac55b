module

public import Hilbert16.Interior.LinkSteps

@[expose] public section

/-! # Feeding bounded intermediate values into the next one-rate transfer -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {f : C.box.Scalar}
    {J : Set Y} {E : ℂ × Y → ℂ} {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R] [NormedSpace ℝ R]
    [IsScalarTower ℝ ℂ R] [FiniteDimensional ℂ R] {F : FramePoint C X → R} {g : Ordinary C X → R}

theorem Signal.feedMap (h : Signal J E) (H : Bridge.Clock C f) (v : X →L[ℝ] ℝ)
    (hf : C.layout.UniformMap (center C X) F g)
    {k : Ordinary C X × R → Y} (hk : AnalyticAt ℂ k (center C X,g (center C X)))
    (hm : J ∈ 𝓝 (k (center C X,g (center C X)))) :
    ∃ b, C.layout.UniformAction (center C X) (fun x => E (action H v x,k (x.2,F x))) b := by
  obtain ⟨P,he,hr,hc,hp⟩ := h H
  let I := {y | AnalyticAt ℂ k y ∧ k y ∈ J}
  have hi : I ∈ 𝓝 (center C X,g (center C X)) := hk.eventually_analyticAt.and (hk.continuousAt.eventually hm)
  let A := P.reindex (I := I) (bg := liftBG (tags C X) R) (a := extra H v ∘ Prod.fst)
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
  exact hf.assign rfl hd R' hR' hc'

end Hilbert16.Interior.Links

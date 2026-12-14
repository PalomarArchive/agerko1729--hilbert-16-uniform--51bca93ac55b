module

public import Hilbert16.Flags.SolveBlocks
public import Hilbert16.Flags.SystemFamily

@[expose] public section

/-! A regular finite-dimensional implicit solve has a transfer expansion
on the same flag and ordinary chart as its constraints. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)

lemma solvable_fin (d : ℕ) : L.Solvable (Fin d → ℂ) := by
  induction d with
  | zero => exact L.solvable_subsingleton
  | succ d ih =>
    let P : ((Fin d → ℂ) × ℂ) ≃L[ℂ] (Fin (d+1) → ℂ) := (LinearEquiv.ofFinrankEq ((Fin d → ℂ) × ℂ) (Fin (d+1) → ℂ)
      (show Module.finrank ℂ _ = _ by simp [Module.finrank_prod])).toContinuousLinearEquiv
    have H : L.Solvable ((Fin d → ℂ) × ℂ) := ih.blocks L.solvable_scalar
    intro Y _ _ _ _ _ bg y b F g hf hz hd
    exact H.equiv P hf hz hd

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
def coordinates : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
  (LinearEquiv.ofFinrankEq E _ (by simp)).toContinuousLinearEquiv

lemma solvable_finite [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] : L.Solvable E := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  intro Y _ _ _ _ _ bg y b F g hf hz hd
  exact Solvable.equiv (L.solvable_fin (Module.finrank ℂ E)) (coordinates (E := E)).symm hf hz hd

variable {L} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → E} {g : Y → E}
  (h : L.GermMap bg y F g)
include h

theorem GermMap.analytic : AnalyticAt ℂ g y := by
  let P := coordinates (E := E)
  have ha : AnalyticAt ℂ (P ∘ g) y := AnalyticAt.pi fun i =>
    ((h.map P.toContinuousLinearMap) (ContinuousLinearMap.proj i)).analytic
  have he : P.symm ∘ P ∘ g = g := funext fun _ => P.symm_apply_apply _
  rw [← he]
  exact (P.symm.analyticAt _).comp ha

theorem GermMap.limit : Tendsto F (L.ambient bg y) (𝓝 (g y)) := by
  let P := coordinates (E := E)
  have ha : Tendsto (P ∘ F) (L.ambient bg y) (𝓝 (P (g y))) := tendsto_pi_nhds.mpr fun i =>
    ((h.map P.toContinuousLinearMap) (ContinuousLinearMap.proj i)).limit
  have he : P.symm ∘ P ∘ F = F := funext fun _ => P.symm_apply_apply _
  simpa only [he,ContinuousLinearEquiv.symm_apply_apply] using P.symm.continuous.continuousAt.tendsto.comp ha

omit h
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {b : E} {F : Point n (Y × E) → E} {g : Y × E → E}

theorem GermMap.solve (hf : L.GermMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) : Nonempty (L.Solution bg y b F g) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨D,hD⟩ := hd
  let P := ContinuousLinearEquiv.refl ℂ E
  apply Solvable.transform (L.solvable_finite (E := E)) P D.symm hf hz
  have ha : AnalyticAt ℂ (fun t => g (y,t)) b := hf.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hu := D.symm.hasFDerivAt.comp b ha.differentiableAt.hasFDerivAt
  have he : D.symm.toContinuousLinearMap ∘L D.toContinuousLinearMap = ContinuousLinearMap.id ℂ E := by ext; simp
  rw [← hD,he] at hu
  exact hu

end Hilbert16.Flags.Layout

namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [IsScalarTower ℝ ℂ Y] {C : System α} {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ}
  {F : Point C.n Y → ℂ} {g : Y → ℂ} {u : C.box.Scalar}

theorem Slice.classify (h : C.Slice ξ bg C.box.b) (hf : C.M.GermValue bg (ξ C.box.b) F g)
    (hu : ∀ᶠ w in C.box.nearby, F (C.pointAt ξ w) = u w) :
    C.box.Identical u ∨ Nonempty (C.W.First u) := by
  obtain ⟨D,⟨J,hj,hd⟩,he,_⟩ := hf
  obtain ⟨W,hW⟩ := h.reading hj hd
  apply hW.identity_or_first
  filter_upwards [h.ambient.eventually he,hu] with w he hu
  exact he.trans hu

end Hilbert16.Insertion.System





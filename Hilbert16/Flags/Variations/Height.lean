module

public import Hilbert16.Flags.Register
public import Hilbert16.Flags.Variations.Sliding

@[expose] public section

/-! The active logarithmic height itself is an allowed scalar field.
Its ordinary derivative is the corresponding regenerated velocity. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Implicit Transfer Complexify Response
open scoped Classical
variable {α κ ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n q : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {l : Filter κ} {U : κ → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {C : L.Register bg y}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

def heightRow (i : Fin (n+1)) (z : X) := z.1 i

theorem Register.height_field (C : L.Register bg y) (i : Fin (n+1)) :
    heightRow i ∈ C.panel.fields (i.val+1) := by
  apply C.fields_at.mpr
  intro s _
  filter_upwards [s.site] with δ hd
  obtain ⟨H,h⟩ := hd
  let A : X →L[ℝ] ℂ := (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).comp
    (ContinuousLinearMap.fst ℝ _ Y)
  let B : X →L[ℂ] ℂ := (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ _ Y)
  have hv (a : X) : A (lowerPoint i a) = heightRow i a := ite_eq_left le_rfl
  have ha : ExpBound _ H.masks.V (A ∘ lowerPoint i ∘ s.point) :=
    (h.scales i le_rfl).of_le (.of_forall fun _ => (congrArg norm (hv _)).le)
  let S : RowFormula n Y := ⟨A,fun _ => A⟩
  refine ⟨S,H.restore (.pure (fun _ => H.masks.projection A ha)
    (.of_forall fun _ => B.analyticAt _)) ?_⟩
  exact .of_forall fun _ => .of_forall fun w b _ he => (hv b).symm.trans (congrArg A he)

theorem height_sense (v : X) {a : X} (h : L.Balanced bg a)
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) a.2) :
    Response.sense L bg v (heightRow i) a = L.flow bg v i a := by
  let A : X →L[ℝ] ℂ := (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).comp
    (ContinuousLinearMap.fst ℝ _ Y)
  exact (A.hasFDerivAt.comp_hasDerivAt 0 (line_derivative L bg v a h hg)).deriv

end Hilbert16.Flags.Layout


module

public import Hilbert16.Flags.MaskRows
public import Hilbert16.Flags.TrialProjection
public import Hilbert16.Flags.TrialJets

@[expose] public section

/-! Regeneration of the active slots is holomorphic in the
independent variables. Its derivatives at a suppressed input
have exponential growth if the values of the active slots do. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι : Type} {l : Filter ι}

open Layout Transfer
open scoped Classical
variable {α Y : Type} {m : Filter α} {f : Frame α} {n N : ℕ}
    (L : Layout f m n) (i : Fin (n+1)) (z : ι → Point n Y) (t : ι → ℂ)

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y}

variable {L i z t}
def reset (L : Layout f m n) (i : Fin (n+1)) (bg : Fin (n+1) → Y → ℂ) :=
  lowerPoint i ∘ L.rebuild bg

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] in
theorem reset_here {p : Point n Y} (h : L.Balanced bg p) :
    reset L i bg (lowerPoint i p) = lowerPoint i p := by
  change lowerPoint i (L.rebuild bg (lowerPoint i p)) = _
  rw [L.lower_rebuild (bg := bg) (i:=i) (u:=lowerPoint i p) (v := p) (fun _ hj _ => ite_eq_left hj) rfl,h.fixed]

theorem Masks.projection {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Masks l) {x : ι → X}
    (A : X →L[ℝ] E) (h : ExpBound l M.V (A ∘ x)) :
    ExpJets l M.V N (fun _ => A) x := by
  apply M.exp_iff.mpr
  refine Orders.first (.of_forall fun _ => A.contDiff.contDiffAt) (M.moderate.mpr h) fun k _ => ?_
  exact (Orders.const (Rate.const M.rises A)).congr (.of_forall fun _ => .of_forall fun _ => A.fderiv.symm)

structure Active (H : Site L i z t l) (bg : Fin (n+1) → Y → ℂ) (y : Y) : Prop where
  exacts : ∀ᶠ a in l,L.Balanced bg (z a)
  scales : ∀ j ≤ i, ExpBound l H.masks.V (fun a => (z a).1 j)
  base : Tendsto (fun a => (z a).2) l (𝓝 y)
  analytic : ∀ j,L.dep j → AnalyticAt ℂ (bg j) y

variable [CompleteSpace Y] {H : Site L i z t l} {y : Y}
local notation "𝒳" => lowerPoint i ∘ z
local notation "M" => H.masks
local notation "R" => reset L i bg

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
theorem Active.late (h : Active H bg y) : ∀ᶠ a in l,∀ j,L.dep j → AnalyticAt ℂ (bg j) (z a).2 := by
  apply eventually_all.mpr
  intro j
  by_cases hj : L.dep j
  · exact (h.base.eventually (h.analytic j hj).eventually_analyticAt).mono fun _ h _ => h
  exact .of_forall fun _ hh => (hj hh).elim

omit [CompleteSpace Y] in
theorem Active.reset (h : Active H bg y) : (M).Formula (𝒳) (fun _ => R) (fun _ => R) := by
  refine .pure (fun k => ?_) (h.late.mono fun a ha =>
    (lowerPoint_analytic _ _).comp (L.rebuild_analytic bg (w:=lowerPoint i (z a)) ha))
  let u := lowerPoint i ∘ z
  have hh (j) (hj : j ≤ i) : ExpBound l (M).V (fun a => (L.rebuild bg (u a)).1 j) := by
    apply (h.scales j hj).of_le
    filter_upwards [h.exacts] with a ha
    have he := congrArg (fun w => w.1 j) (reset_here (i:=i) ha)
    change (if j ≤ i then (L.rebuild bg (u a)).1 j else 0) = (if j ≤ i then (z a).1 j else 0) at he
    rw [ite_eq_left hj,ite_eq_left hj] at he
    rw [he]
  refine L.balanced_jets (x:=u) (q:=fun _ => L.rebuild bg) (M).large
    (.of_forall fun _ => .of_forall fun _ => L.rebuild_balanced _ _) h.base
    (fun j hj => (h.analytic j hj).restrictScalars.contDiffAt) ?_ hh ?_
  · exact (M).projection (x:=u) (ContinuousLinearMap.snd ℝ _ Y)
      (ExpBound.bounded (M).large (h.base.norm.eventually_le_const (lt_add_one _)))
  intro j hj ht
  let P := (ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ _ Y)
  have hs : ExpBound l (M).V (P ∘ u) :=
    (hh _ hj).of_le (.of_forall fun a => (congrArg norm (L.regenerated_free bg ht (u a))).ge)
  exact ((M).projection P hs).congr (.of_forall fun _ => .of_forall fun _ => (L.regenerated_free bg ht _).symm)


end Hilbert16.Flags.Response

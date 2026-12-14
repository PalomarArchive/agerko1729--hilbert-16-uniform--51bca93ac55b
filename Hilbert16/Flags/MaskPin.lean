module

public import Hilbert16.Flags.MaskComposition

@[expose] public section

/-! A differentiated representative can be adjusted by a
constant to keep exact agreement at the input. This correction
changes no positive-order jet. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}

variable (M : Masks l)
open Reexpansion (compose)

def pin (p : X) (f q : X → Y) (s : X) := q s + (f p - q p)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
@[simp] theorem pin_here (p : X) (f q : X → Y) : pin p f q p = f p := by simp [pin]

theorem Twin.pin (h : Twin D n x f q) (ha : 0 ≤ D.a) :
    Twin D n x f (fun i => pin (x i) (f i) (q i)) := by
  have he : Orders l D.U D.a n x (fun i _ => -(f i (x i) - q i (x i))) := .const h.value.diff.neg
  refine Twin.of_gap ha h.live ((h.gap.add D.large he).congr (.of_forall fun i => .of_forall fun y => ?_))
  change f i y - q i y + -(f i (x i) - q i (x i)) = f i y - (q i y + (f i (x i) - q i (x i)))
  abel

theorem Masks.Pair.pin {M : Masks l} (h : M.Pair n x f q) :
    M.Pair n x f (fun i => pin (x i) (f i) (q i)) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.pin ha.le⟩

def partialValue (w : X) (f : X → Y) (s : X) := fderiv ℝ f s w

theorem Masks.Pair.partial {M : Masks l} (h : M.Pair (n+1) x f q) (w : X) :
    M.Pair n x (partialValue w ∘ f) (partialValue w ∘ q) :=
  h.deriv.linear (ContinuousLinearMap.apply ℝ Y w)

variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]

theorem partial_hol {p : X} {H : X → Y} (h : AnalyticAt ℂ H p) (w : X) :
    AnalyticAt ℂ (partialValue w H) p := by
  have hh := ((ContinuousLinearMap.apply ℂ Y w).analyticAt _).comp h.fderiv
  refine hh.congr ?_
  filter_upwards [h.eventually_analyticAt] with y hy
  unfold partialValue
  rw [(hy.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl


end Hilbert16.Flags.Response

module

public import Hilbert16.Insertion.AmbientDiff
public import Hilbert16.Insertion.TraceRoot

@[expose] public section

/-! Bounded calculations before any change of variables. An
independent derivative can still be read after appending slots. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

inductive RawTerm (S : Set (X → ℝ)) : (X → ℝ) → Prop
  | input {f} (h : f ∈ S) : RawTerm S f
  | const (c : ℝ) : RawTerm S (fun _ => c)
  | add {f g} (h : RawTerm S f) (k : RawTerm S g) : RawTerm S (f+g)
  | neg {f} (h : RawTerm S f) : RawTerm S (-f)
  | mul {f g} (h : RawTerm S f) (k : RawTerm S g) : RawTerm S (f*g)
  | diff {f} (h : RawTerm S f) (v : X) : RawTerm S (Scales.diff f v)

namespace RawTerm
def ring (S : Set (X → ℝ)) : Subring (X → ℝ) where
  carrier := {f | RawTerm S f}
  one_mem' := const 1
  zero_mem' := const 0
  add_mem' := add
  neg_mem' := neg
  mul_mem' := mul

variable {S : Set (X → ℝ)} {T : Set (Y → ℝ)} {f : X → ℝ} (h : RawTerm S f)
include h

theorem core {l : Filter X} (ha : ∀ f ∈ S, Core l f) : Core l f := by
  induction h with
  | input hf => exact ha _ hf
  | const c => exact Core.const c
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.map (-ContinuousLinearMap.id ℝ ℝ)
  | mul _ _ ih ik => exact ih.smul ik
  | diff _ v ih => exact ih.diff.map (ContinuousLinearMap.apply ℝ ℝ v)

variable [FiniteDimensional ℝ X]

theorem pre (q : Y →L[ℝ] X) (hq : Surjective q) (hs : ∀ f ∈ S, RawTerm T (f ∘ q)) : RawTerm T (f ∘ q) := by
  induction h with
  | input hf => exact hs _ hf
  | const c => exact const c
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | diff _ v ih =>
    obtain ⟨w,rfl⟩ := hq v
    rw [← surj_diff q hq]
    exact ih.diff _

theorem calculated {D : Chart} {L : HitFloor} {U : Set D.Scalar} (q : D.box.X × D.box.Y →L[ℝ] X)
    (hq : Surjective q) (hs : ∀ f ∈ S, Calculated D L U (f ∘ q)) : Calculated D L U (f ∘ q) := by
  induction h with
  | input hf => exact hs _ hf
  | const c => exact .constant c
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | diff _ v ih =>
    obtain ⟨w,rfl⟩ := hq v
    rw [← surj_diff q hq]
    exact ih.diff _

omit h
theorem model {D : Chart} {L : HitFloor} {p : D.box.X × D.box.Y → X}
    (ht : Cleared.ChartTrace (ring S) D L p) {l : Filter X} (hp : Tendsto p D.box.ranges l)
    (hi : ∀ f ∈ S, Core l f) : Cleared.Model (ring S) D L p := by
  refine ht.model (fun c => const c) ?_ (fun _ h v => diff h v)
  intro u hu
  apply eventually_bind.mpr
  filter_upwards [hp.eventually (core hu hi).analytic,ht.analytic.filter_mono D.box.ranges_le_nearby] with z hy hx
  exact hx.continuousAt.eventually hy.eventually_analyticAt

end RawTerm
end Hilbert16.Insertion

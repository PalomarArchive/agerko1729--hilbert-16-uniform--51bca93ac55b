module

public import Hilbert16.Flags.ScalarChild

@[expose] public section

/-! A designated derivative on a family of trial curves.
The measured derivative may differ by a flat error. Keeping
the representative independent of the trial permits iteration. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

structure Probe (V : Type) where
  I : Type
  l : Filter I
  z : I → ℂ
  large : Tendsto (Complex.re ∘ z) l atTop
  sample : I → ℂ → V
  anchor : I → ℂ

namespace Probe
variable (P : Probe V)
def point (i : P.I) := P.sample i (P.anchor i)
def read (f : V → ℂ) := f ∘ P.point
def grade := valueGrade P.large
def error (f g : V → ℂ) (v : ℂ) (i : P.I) :=
  fderiv ℝ (f ∘ P.sample i) (P.anchor i) v - v * P.read g i

structure Has (f g : V → ℂ) : Prop where
  diff : ∀ᶠ i in P.l, DifferentiableAt ℝ (f ∘ P.sample i) (P.anchor i)
  slow : P.grade.holds 0 (P.read f)
  flat : ∀ v a,P.grade.holds a (P.error f g v)

theorem Has.const (c : ℂ) : P.Has (fun _ => c) 0 :=
  ⟨.of_forall fun _ => differentiableAt_const _,Rate.const P.large c,
    fun v a => Rate.zero (.of_forall fun i => by simp [error,read,Function.comp_def])⟩

variable {P} {f f' g g' : V → ℂ}
theorem Has.congr (h : P.Has f f') (hf : ∀ᶠ i in P.l, f ∘ P.sample i =ᶠ[𝓝 (P.anchor i)] g ∘ P.sample i)
    (hg : P.read f' =ᶠ[P.l] P.read g') : P.Has g g' := by
  refine ⟨(h.diff.and hf).mono fun _ h => h.1.congr_of_eventuallyEq h.2.symm,
    Rate.congr h.slow (hf.mono fun _ h => h.self_of_nhds),fun v a => Rate.congr (h.flat v a) ?_⟩
  filter_upwards [hf,hg] with i hi hg
  rw [error,error,hi.fderiv_eq,hg]

theorem Has.hol (h : ∀ᶠ i in P.l, HasDerivAt (f ∘ P.sample i) (P.read g i) (P.anchor i))
    (hb : P.grade.holds 0 (P.read f)) : P.Has f g := by
  refine ⟨h.mono fun _ hi => hi.differentiableAt.restrictScalars ℝ,hb,fun v a => Rate.zero ?_⟩
  filter_upwards [h] with i hi
  rw [error,(hi.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact sub_self _

end Probe

end Hilbert16.Flags.Response

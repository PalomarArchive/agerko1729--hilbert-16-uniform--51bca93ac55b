module

public import Hilbert16.Flags.FrozenResponse

@[expose] public section

/-! Arithmetic operations preserve the scalar response,
including the same flatness scale for the error. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

namespace Probe
variable {P : Probe V} {f f' g g' : V → ℂ}

theorem Has.add (h : P.Has f f') (k : P.Has g g') : P.Has (f+g) (f'+g') := by
  refine ⟨(h.diff.and k.diff).mono fun _ hi => hi.1.add hi.2,P.grade.add h.slow k.slow,fun v a => ?_⟩
  refine Rate.congr (P.grade.add (h.flat v a) (k.flat v a)) ?_
  filter_upwards [h.diff,k.diff] with i hf hg
  have hh := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change fderiv ℝ ((f+g) ∘ P.sample i) _ = _ at hh
  simp only [Pi.add_apply,error,hh,add_apply,read,comp_apply]
  ring

theorem Has.mul (h : P.Has f f') (k : P.Has g g') : P.Has (f*g) (f*g'+g*f') := by
  refine ⟨(h.diff.and k.diff).mono fun _ hi => hi.1.mul hi.2,P.grade.left h.slow k.slow,fun v a => ?_⟩
  refine Rate.congr (P.grade.add (P.grade.left h.slow (k.flat v a)) (P.grade.left k.slow (h.flat v a))) ?_
  filter_upwards [h.diff,k.diff] with i hf hg
  have hh := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ ((f*g) ∘ P.sample i) _ = _ at hh
  simp only [Pi.add_apply,Pi.mul_apply,error,hh,add_apply,smul_apply,smul_eq_mul,read,comp_apply,point]
  ring

theorem Has.neg (h : P.Has f f') : P.Has (-f) (-f') := by
  have hh := (Has.const P (-1)).mul h
  change P.Has (-1*f) (-1*f'+f*0) at hh
  simpa using hh

theorem Has.sum {I : Type*} {f g : I → V → ℂ} (s : Finset I) (h : ∀ i ∈ s,P.Has (f i) (g i)) :
    P.Has (∑ i ∈ s,f i) (∑ i ∈ s,g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Has.const P 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Probe

end Hilbert16.Flags.Response

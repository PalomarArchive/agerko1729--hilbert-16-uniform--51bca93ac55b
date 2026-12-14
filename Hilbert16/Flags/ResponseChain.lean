module

public import Hilbert16.Flags.ResponseAlgebra

@[expose] public section

/-! The analytic chain rule applies to a finite tuple of
frozen derivatives when the partials are subexponential. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

namespace Probe
variable {P : Probe V} {f f' g g' : V → ℂ}

open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] (F : (I → ℂ) → ℂ)

def column (j : I) (w : I → ℂ) := fderiv ℂ F w (Pi.single j 1)
def response (q g : V → I → ℂ) : V → ℂ :=
  ∑ j, (column F j ∘ q) * fun w => g w j

theorem expand (u v : I → ℂ) : fderiv ℂ F u v = ∑ j, column F j u * v j := by
  have he : v = ∑ j, v j • Pi.single j (1:ℂ) := by
    funext t
    simp [Pi.single_apply]
  nth_rw 1 [he]
  simp only [map_sum,map_smul,smul_eq_mul,column,mul_comm]

theorem Has.chain {q g : V → I → ℂ}
    (hq : ∀ j, P.Has (fun w => q w j) (fun w => g w j))
    (hf : ∀ᶠ i in P.l, DifferentiableAt ℂ F (q (P.point i)))
    (hs : P.grade.holds 0 (P.read (F ∘ q)))
    (ht : ∀ j, P.grade.holds 0 (P.read (column F j ∘ q))) :
    P.Has (F ∘ q) (response F q g) := by
  have hu : ∀ᶠ i in P.l, HasFDerivAt ((F ∘ q) ∘ P.sample i)
      (((fderiv ℂ F (q (P.point i))).restrictScalars ℝ).comp
          (ContinuousLinearMap.pi (fun j => fderiv ℝ ((fun w => q w j) ∘ P.sample i) (P.anchor i)))) (P.anchor i) := by
    filter_upwards [hf,eventually_all.mpr (fun j => (hq j).diff)] with i hi hh
    exact (hi.hasFDerivAt.restrictScalars ℝ).comp (P.anchor i) (hasFDerivAt_pi.mpr (fun j => (hh j).hasFDerivAt))
  refine ⟨hu.mono fun _ hi => hi.differentiableAt,hs,fun v a => ?_⟩
  have h : P.grade.holds a (∑ j, P.read (column F j ∘ q) * P.error (fun w => q w j) (fun w => g w j) v) :=
    P.grade.sum fun j _ => P.grade.left (ht j) ((hq j).flat v a)
  refine Rate.congr h ?_
  filter_upwards [hu] with i hi
  simp only [error,read,comp_apply,hi.fderiv,response,Finset.sum_apply,Pi.mul_apply]
  change _ = fderiv ℂ F (q (P.point i)) (fun j => fderiv ℝ _ _ v) - _
  rw [expand,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end Probe

end Hilbert16.Flags.Response

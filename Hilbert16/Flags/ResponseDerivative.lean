module

public import Hilbert16.Flags.ResponseQuotient

@[expose] public section

/-! The loss in the differentiated value estimate is
controlled by the second derivative and the chosen step. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

namespace QuotientEstimate
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ}
  (f : ι → ℝ → ℂ)

variable {f}
include hu

theorem interpolate {c : ℝ}
    (hf : ∀ᶠ q in zone l,ContDiffAt ℝ 2 (f q.1) (q.2*step U a q.1))
    (hv : StripRate l U (a+c) (stretch f U a))
    (hb : StripRate l U b (stretch (df (df f)) U a)) (hc : c ≤ a+b) :
    Rate l U c (fun i => df f i 0) := by
  have hr := ((remainder hu hf hb).endpoint (t := 1) ⟨zero_le_one,le_rfl⟩).weaken (add_le_add_right hc a)
  have ht := (hv.endpoint (t := 1) ⟨zero_le_one,le_rfl⟩).add
    (hv.endpoint (t := 0) ⟨le_rfl,zero_le_one⟩).neg hu
  have hg : Rate l U (a+c) (fun i => (step U a i:ℂ)*df f i 0) := by
    refine (ht.add hr.neg hu).congr (.of_forall fun i => ?_)
    simp only [stretch,one_smul,one_mul,zero_mul]
    ring
  have he := (precise hu (-a)).product hg (v := fun i => (step U (-a) i:ℂ)*((step U a i:ℂ)*df f i 0))
    (.of_forall fun _ => norm_mul_le _ _)
  rw [neg_add_cancel_left] at he
  refine he.congr (.of_forall fun i => ?_)
  dsimp only
  rw [← mul_assoc,← Complex.ofReal_mul,step,step,← Real.exp_add,neg_neg,neg_mul,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]

end QuotientEstimate

end Hilbert16.Flags.Response

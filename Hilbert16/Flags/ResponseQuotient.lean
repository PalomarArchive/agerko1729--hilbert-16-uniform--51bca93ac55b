module

public import Hilbert16.Flags.ResponseTrack

@[expose] public section

/-! Differentiation of an arbitrarily precise value estimate
can spend a fixed jet bound. The step is exponential in
the current real height. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

namespace QuotientEstimate
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ}
  (f : ι → ℝ → ℂ)

def step (U : ι → ℝ) (a : ℝ) (i : ι) := Real.exp (-a * U i)
def stretch (U : ι → ℝ) (a : ℝ) (i : ι) (t : ℝ) := f i (t * step U a i)
def df := fun i => deriv (f i)

theorem stretch_deriv {i : ι} {t : ℝ} (h : DifferentiableAt ℝ (f i) (t*step U a i)) :
    HasDerivAt (stretch f U a i) ((step U a i:ℂ) * stretch (df f) U a i t) t := by
  have ht := (hasDerivAt_id' t).mul_const (step U a i)
  rw [one_mul] at ht
  have hh := h.hasDerivAt.scomp_of_eq t ht rfl
  rw [Complex.real_smul] at hh; exact hh

include hu in
theorem precise (a : ℝ) : Rate l U a (fun i => (step U a i:ℂ)) := by
  intro b hb
  filter_upwards [hu.eventually_ge_atTop 0] with i hi
  rw [step,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hb.le) hi

variable {f}
include hu
theorem oscillation (hd : ∀ᶠ q in zone l,DifferentiableAt ℝ (f q.1) (q.2*step U a q.1))
    (hb : StripRate l U b (stretch (df f) U a)) :
    StripRate l U (a+b) (fun i t => stretch f U a i t - f i 0) := by
  refine (hb.mul_left (precise hu a)).primitive ?_ (.of_forall fun _ => by simp [stretch])
  filter_upwards [hd] with q hq
  exact (stretch_deriv f hq).sub_const _

theorem remainder (hf : ∀ᶠ q in zone l,ContDiffAt ℝ 2 (f q.1) (q.2*step U a q.1))
    (hb : StripRate l U b (stretch (df (df f)) U a)) :
    StripRate l U (a+(a+b)) (fun i t => stretch f U a i t - f i 0 - t • ((step U a i:ℂ)*df f i 0)) := by
  have hg : ∀ᶠ q in zone l,DifferentiableAt ℝ (df f q.1) (q.2*step U a q.1) :=
    hf.mono fun _ hi => (hi.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine ((oscillation hu hg hb).mul_left (precise hu a)).primitive ?_ (.of_forall fun _ => by simp [stretch])
  filter_upwards [hf] with q hq
  rw [mul_sub]
  have ht := (hasDerivAt_id' q.2).smul_const ((step U a q.1:ℂ)*df f q.1 0)
  rw [one_smul] at ht
  exact ((stretch_deriv f (hq.differentiableAt (by norm_num))).sub_const _).sub ht
end QuotientEstimate

end Hilbert16.Flags.Response

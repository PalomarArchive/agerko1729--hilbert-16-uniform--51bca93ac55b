module

public import Hilbert16.Flags.TaylorTrack

@[expose] public section

/-! Taylor's formula with a uniformly flat error in the
recurrence for the directional derivatives. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ}
  {d : ι → ℂ} {f g : ι → ℝ → ℂ}


namespace TaylorTrack
variable {F : ℕ → ι → ℝ → ℂ} (h : TaylorTrack l U d F) (hd : Rate l U b d)
include hu h hd

theorem remainder (n k : ℕ) : StripRate l U (n*b) (rem F d n k) := by
  induction n generalizing k with
  | zero =>
    have he : rem F d 0 k = F k := funext fun i => funext fun t => by simp [rem,poly]
    rw [he,Nat.cast_zero,zero_mul]; exact h.bound k
  | succ n ih =>
    have hr := (ih (k+1)).mul_left hd
    rw [show b + n*b = (↑(n+1):ℝ)*b by push_cast; ring] at hr
    let g := fun i t => (deriv (F k i) t - d i * F (k+1) i t) + d i * rem F d n (k+1) i t
    have hg : StripRate l U ((↑(n+1):ℝ)*b) g := (h.defect k _).add hr (hu.comp tendsto_fst)
    refine hg.primitive ?_ (.of_forall fun i => by simp [rem,poly_zero,table])
    filter_upwards [h.smooth k] with q hq
    let i := q.1
    let t := q.2
    have hp := poly_deriv (table F d k) n (t,i)
    rw [poly_next] at hp
    have he : deriv (F k i) t - d i * poly (table F d (k+1)) n (t,i) = g i t := by
      unfold g rem; ring
    rw [← he]
    exact hq.hasDerivAt.sub hp

def coeff (F : ℕ → ι → ℝ → ℂ) (k : ℕ) (i : ι) := F k i 0 / k.factorial

omit hd in
theorem slow (k : ℕ) : Rate l U 0 (coeff F k) := by
  have hh := (h.bound k).endpoint (t := 0) ⟨le_rfl,zero_le_one⟩
  have ht := hh.product (Rate.const hu (k.factorial:ℂ)⁻¹) (v := fun i => F k i 0 * (k.factorial:ℂ)⁻¹)
    (.of_forall fun _ => norm_mul_le _ _)
  rw [zero_add] at ht
  exact ht.congr (.of_forall fun _ => (div_eq_mul_inv ..).symm)

theorem endpoint (n : ℕ) :
    Rate l U (n*b) ((fun i => F 0 i 1) - ∑ k ∈ Finset.range n, coeff F k * d^k) := by
  have hr := (h.remainder hu hd n 0).endpoint (t := 1) ⟨zero_le_one,le_rfl⟩
  refine hr.congr (.of_forall fun i => ?_)
  simp only [rem,poly,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
  refine congrArg (fun s => F 0 i 1 - s) (Finset.sum_congr rfl fun j _ => ?_)
  simp only [coeff,divided,table,zero_add,one_pow,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one]
  ring

end TaylorTrack

end Hilbert16.Flags.TrialSegment

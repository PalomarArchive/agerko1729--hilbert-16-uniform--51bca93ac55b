module

public import Hilbert16.Flags.TaylorSegment

@[expose] public section

/-! On the straight segment of a scalar root displacement,
real directional derivatives may have flat conjugate errors. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ}
  {d : ι → ℂ} {f g : ι → ℝ → ℂ}

def StripRate (l : Filter ι) (U : ι → ℝ) (a : ℝ) (f : ι → ℝ → ℂ) :=
  Rate (zone l) (U ∘ Prod.fst) a (uncurry f)

theorem StripRate.endpoint (h : StripRate l U a f) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Rate l U a (fun i => f i t) := fun q hq => (tendsto_section ht).eventually (h q hq)

theorem StripRate.mul_left (h : StripRate l U a f) (hd : Rate l U b d) :
    StripRate l U (b+a) (fun i t => d i * f i t) := by
  have hv : Rate (zone l) (U ∘ Prod.fst) b (d ∘ Prod.fst) := fun q hq => tendsto_fst.eventually (hd q hq)
  exact hv.product h (.of_forall fun _ => norm_mul_le _ _)

theorem StripRate.primitive (h : StripRate l U a g)
    (hs : ∀ᶠ q in zone l, HasDerivAt (f q.1) (g q.1 q.2) q.2) (hz : ∀ᶠ i in l, f i 0 = 0) :
    StripRate l U a f := by
  intro r hr
  apply eventually_prod_principal_iff.mpr
  filter_upwards [eventually_prod_principal_iff.mp hs,hz,eventually_prod_principal_iff.mp (h r hr)] with i hi hz hb
  intro t ht
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (f := f i) (f' := g i) (C := Real.exp (-r*U i))
    (fun s hs => (hi s hs).hasDerivWithinAt) (fun s hs => hb s (Ico_subset_Icc_self hs)) t ht
  rw [hz,sub_zero,sub_zero] at hh
  exact hh.trans (mul_le_of_le_one_right (Real.exp_nonneg _) ht.2)

structure TaylorTrack (l : Filter ι) (U : ι → ℝ) (d : ι → ℂ) (F : ℕ → ι → ℝ → ℂ) : Prop where
  smooth : ∀ k, ∀ᶠ q in zone l, DifferentiableAt ℝ (F k q.1) q.2
  bound : ∀ k, StripRate l U 0 (F k)
  defect : ∀ k r, StripRate l U r (fun i t => deriv (F k i) t - d i * F (k+1) i t)

namespace TaylorTrack
variable (F : ℕ → ι → ℝ → ℂ) (d : ι → ℂ)

def table (k j : ℕ) (p : ℝ × ι) := d p.2 ^ j * F (k+j) p.2 p.1
def rem (n k : ℕ) (i : ι) (t : ℝ) := F k i t - poly (table F d k) n (t,i)

theorem poly_next (n k : ℕ) (i : ι) (t : ℝ) :
    poly (next (table F d k)) n (t,i) = d i * poly (table F d (k+1)) n (t,i) := by
  unfold poly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [next,table,show k+(j+1)=k+1+j by omega,pow_succ',mul_assoc ,mul_smul_comm]
end TaylorTrack

end Hilbert16.Flags.TrialSegment

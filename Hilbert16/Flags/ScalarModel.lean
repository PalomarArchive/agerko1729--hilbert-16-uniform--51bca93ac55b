module

public import Hilbert16.Flags.ScalarWaves

@[expose] public section

/-! Evaluation of the scalar surrogate in the ring of physical
values. The constant and linear terms of the next equation
are separated without a unit assumption on the recipe ring. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

variable (φ : R →+* T) (χ : Multiplicative (Exponent 1) →* T) (C : ScalarArray R)
  (H : R) (κ : ℝ) (N : ℕ) (d : T)

def waveSum := ∑ p ∈ S.below κ, (∑ k ∈ Finset.range N, φ (C p k) * d^k) * χ (.ofAdd p)

theorem waveSum_words : S.waveSum φ χ C κ N d =
    ∑ w ∈ short Unit N, S.value φ χ κ (S.packet C w) * (w.map fun _ => d).prod := by
  unfold waveSum
  simp_rw [value_eq,Finset.sum_mul]
  rw [Finset.sum_comm (s := short Unit N)]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [S.packet_coeff C _ (S.mem_below.mp hp).1,mul_right_comm _ (χ _) _,← Finset.sum_mul]
  rw [sum_short_scalar (fun k => φ (C p k))]

theorem rest_sum (hκ : 0 < κ) (hN : 1 < N) :
    S.waveSum φ χ (restArray C H) κ N d =
      φ H * (S.waveSum φ χ C κ N d - φ (C 0 0) - φ (C 0 1) * d) := by
  classical
  have h₀ : (0:Exponent 1) ∈ S.below κ := S.mem_below.mpr ⟨S.M.zero_mem,hκ⟩
  have ht (p) (k) : φ (restArray C H p k) * d^k = φ H *
      (φ (C p k) * d^k - (if p = 0 then if k = 0 then φ (C 0 0) else 0 else 0)
       - (if p = 0 then if k = 1 then φ (C 0 1)*d else 0 else 0)) := by
    by_cases hp : p = 0
    · subst p
      rcases k with _|_|k <;> simp [restArray,mul_assoc]
    simp [restArray,hp,mul_assoc]
  unfold waveSum
  simp_rw [ht,← Finset.mul_sum,mul_assoc,← Finset.mul_sum]
  simp [Finset.sum_sub_distrib,sub_mul,ite_mul,h₀,hN,show 0<N by omega]

theorem scalar_model (hκ : 0 < κ) (hN : 1 < N) (i : Unit) :
    S.model φ χ κ 1 (S.scalarTerms C H) (short Unit N) (fun _ => d) i =
      d + φ H * (S.waveSum φ χ C κ N d - φ (C 0 0) - φ (C 0 1)*d) := by
  rw [model,Grade.polyValue,map_one,Matrix.one_mulVec,← S.rest_sum φ χ C H κ N d hκ hN,S.waveSum_words]
  rfl

end Hilbert16.Flags.Spectrum

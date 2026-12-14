module

public import Hilbert16.Transfer.Sector.Packet

@[expose] public section

/-! Summing the homogeneous coefficients gives a sectorial
row with a single Gevrey radius. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}
open Gevrey
variable {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}

namespace Packet
variable (H : Packet I J b s) {y : Y} {σ : Bool}

def fn (σ : Bool) (n : ℕ) (x : ℂ × Y) := ∑' i,H.part σ n i x
def jet (n j : ℕ) (y : Y) := ∑' i,H.terms n i j y

lemma parts (n : ℕ) (hz : z ∈ (half σ b).region) (hy : y ∈ J) :
    HasSum (fun i => H.part σ n i (z,y)) (H.fn σ n (z,y)) :=
  ((H.sums.mul_right _).of_norm_bounded (fun i => H.point_bound n i hz hy)).hasSum

lemma jets (n j : ℕ) (hy : y ∈ J) :
    HasSum (fun i => H.terms n i j y) (H.jet n j y) :=
  ((H.sums.mul_right _).of_norm_bounded (fun i => H.terms_bound n i j hy)).hasSum

include H in
lemma bounded (n : ℕ) (hz : z ∈ (half σ b).region) :
    growth s n z ≤ Real.exp (s*n*Real.log (1+2*n)) := by
  have hu := (half σ b).sizeR z
  have hp := (half σ b).big hz
  have he := norm_pos_iff.mpr ((half σ b).nz hz)
  have ht := Nat.cast_nonneg (α:=ℝ) n
  have := H.unit
  unfold growth
  gcongr
  rw [max_le_iff,div_le_iff₀ he]
  constructor
  · linarith
  linarith only [he,mul_le_mul_of_nonneg_left (hp.trans hu) ht]

lemma fn_hol (σ : Bool) (n : ℕ) : AnalyticOnNhd ℂ (H.fn σ n) ((half σ b).region ×ˢ J) := by
  refine AnalyticSeries.on_open ((half σ b).isOpen.prod H.openJ)
    (H.sums.mul_right ((1/16)^n*Real.exp (s*n*Real.log (1+2*n)))) (H.part_hol σ n) ?_
  rintro i ⟨z,y⟩ ⟨hz,hy⟩
  have := H.nonneg i
  refine (H.point_bound n i hz hy).trans ?_
  gcongr
  exact H.bounded n hz

lemma jet_hol (n j : ℕ) : AnalyticOnNhd ℂ (H.jet n j) J :=
  AnalyticSeries.on_open H.openJ (H.sums.mul_right _) (fun i => H.terms_hol n i j) (fun i _ hy => H.terms_bound n i j hy)

lemma jet_est (n j : ℕ) (hy : y ∈ J) : ‖H.jet n j y‖ ≤ major (H.B*(1/16)^n) H.A j := by
  refine ((H.jets n j hy).norm_le_of_bounded (H.sums.hasSum.mul_right _) (fun i => H.terms_bound n i j hy)).trans ?_
  unfold B major
  have := H.large
  rw [← mul_assoc,← mul_assoc]
  gcongr
  linarith

lemma fn_est (n j : ℕ) (hz : z ∈ (half σ b).region) (hy : y ∈ J) :
    ‖H.fn σ n (z,y)-sum (fun i => H.jet n i y*z⁻¹^i) j‖ ≤
      major (H.B*(1/16)^n*growth s n z) (H.A/‖z‖) j := by
  have ht := (H.parts n hz hy).sub (hasSum_sum (s := Finset.range j) (fun i _ => (H.jets n i hy).mul_right (z⁻¹^i)))
  refine (ht.norm_le_of_bounded (H.sums.hasSum.mul_right _) (fun i => H.rem_bound n i j hz hy)).trans ?_
  unfold B major
  have := H.large
  have hh : 0 < growth s n z := Real.exp_pos _
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  gcongr
  linarith

def row : Row J b s :=
  ⟨H.fn,H.jet,H.B,H.A,H.bpos,H.large,H.fn_hol,H.jet_hol,fun n j _ hy => H.jet_est n j hy,
    fun _ n j _ hz _ hy => H.fn_est n j hz hy⟩

theorem read (hz : z ∈ (half σ b).region) (hy : y ∈ J) (u : ℝ) (x : ℂ) :
    HasSum (fun i => gate u (H.index i) * (x^H.index i * H.point σ i (z,y))) (H.row.read σ u z x y) := by
  have ht := hasSum_sum (s := Finset.range ⌈u⌉₊) (fun n _ => ((H.parts n hz hy).mul_left (x^n)).mul_left (gate u n))
  refine ht.congr_fun ?_
  intro i
  symm
  rw [Finset.sum_eq_single (H.index i)]
  · simp [part]
  · intro n _ hn; simp [part,Ne.symm hn]
  intro hi
  have hv := (Nat.le_ceil u).trans (Nat.cast_le.mpr (not_lt.mp (mt Finset.mem_range.mpr hi)))
  simp [gate_zero hv]

end Packet
end Hilbert16.Transfer.Sector


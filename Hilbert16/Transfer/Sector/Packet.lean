module

public import Hilbert16.Transfer.Sector.Normal
public import Hilbert16.Transfer.Layer.Sums

@[expose] public section

/-! A summable family of separately homogeneous coefficients.
The positive slow charges are collected after taking a
common inverse-power jet for the two lateral sectors. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}
open Gevrey
variable {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}


structure Packet (I : Type) (J : Set Y) (b s : ℝ) where
  index : I → ℕ
  D : I → Profile
  K : Bool → I → Kernel
  M : I → ℝ
  k : ℝ
  C : ℝ
  a : ℝ
  high : ∀ i, (D i).high ≤ s * index i + a
  unit : 0 ≤ s
  small : s ≤ 1
  size : 1 ≤ C
  shift : 1 ≤ k
  pos : 0 ≤ a
  valid : ∀ σ i, Valid (half σ b) (D i) k C (K σ i) (M i)
  common : ∀ σ i, (K σ i).coeff = (K true i).coeff
  amp : I → Y → ℂ
  openJ : IsOpen J
  hol : ∀ i, AnalyticOnNhd ℂ (amp i) J
  W : I → ℝ
  nonneg : ∀ i, 0 ≤ W i
  sums : Summable W
  bound : ∀ i y, y ∈ J → ‖amp i y‖*(3*M i*(D i).reserve k a (index i)) ≤ W i * (1/16)^index i

namespace Packet
variable (H : Packet I J b s) {y : Y} {σ : Bool}

def A := 48*H.k*H.C
def B := 1 + ∑' i,H.W i
lemma large : 1 ≤ H.A := by unfold A; nlinarith [H.size,H.shift]
lemma bpos : 0 < H.B := by unfold B; have : 0 ≤ ∑' i,H.W i := tsum_nonneg H.nonneg; positivity

def point (σ : Bool) (i : I) (x : ℂ × Y) := H.amp i x.2 * (H.K σ i).unit (H.D i).exp x.1
def coeff (i : I) (j : ℕ) (y : Y) := H.amp i y * (H.K true i).coeff j
def part (σ : Bool) (n : ℕ) (i : I) := if H.index i=n then H.point σ i else 0
def terms (n : ℕ) (i : I) (j : ℕ) := if H.index i=n then H.coeff i j else 0

lemma part_hol (σ : Bool) (n : ℕ) (i : I) : AnalyticOnNhd ℂ (H.part σ n i) ((half σ b).region ×ˢ J) := by
  unfold part; split_ifs
  · exact fun _ hx => ((H.hol _ _ hx.2).comp_of_eq analyticAt_snd rfl).mul
      (((H.valid σ i).unit_hol hx.1).comp_of_eq analyticAt_fst rfl)
  exact fun _ _ => analyticAt_const

lemma terms_hol (n : ℕ) (i : I) (j : ℕ) : AnalyticOnNhd ℂ (H.terms n i j) J := by
  unfold terms; split_ifs
  · exact fun _ hy => (H.hol _ _ hy).mul analyticAt_const
  exact fun _ _ => analyticAt_const

lemma terms_bound (n : ℕ) (i : I) (j : ℕ) (hy : y ∈ J) :
    ‖H.terms n i j y‖ ≤ H.W i * major ((1/16)^n) H.A j := by
  have ha := H.large
  have hm := H.nonneg i
  unfold terms
  split_ifs with hi
  · rw [coeff,norm_mul]
    have ht := (H.valid true i).unit_coef H.pos (H.index i) j
    refine (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_
    rw [← hi]
    unfold major
    rw [← mul_assoc,← mul_assoc,← mul_assoc (H.W _),← mul_assoc (H.W _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (H.bound _ _ hy) (by
      change 0 ≤ H.A^j; positivity)) (by positivity)
  simp only [Pi.zero_apply,norm_zero,major]; positivity

lemma rem_bound (n : ℕ) (i : I) (j : ℕ) (hz : z ∈ (half σ b).region) (hy : y ∈ J) :
    ‖H.part σ n i (z,y)-sum (fun l => H.terms n i l y*z⁻¹^l) j‖ ≤
      H.W i * major ((1/16)^n*growth s n z) (H.A/‖z‖) j := by
  have hg : 0 < growth s n z := Real.exp_pos _
  have ht := H.large
  have hm := H.nonneg i
  unfold part terms
  by_cases hi : H.index i=n
  · simp only [ite_eq_left hi,point,coeff,sum,mul_assoc,← Finset.mul_sum,← mul_sub,norm_mul]
    have he := (H.valid σ i).unit_estimate H.unit H.small H.pos (H.high i) hz j
    rw [H.common] at he
    refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_
    have hh := H.bound i y hy
    rw [hi] at hh ⊢
    unfold major
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc (H.W _),← mul_assoc (H.W _),← mul_assoc (H.W _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hg.le)
      (by change 0 ≤ (H.A/‖z‖)^j; positivity)) (by positivity)
  simp only [ite_eq_right hi,Pi.zero_apply,sum,zero_mul,Finset.sum_const_zero,sub_zero,norm_zero,major]
  positivity

lemma point_bound (n : ℕ) (i : I) (hz : z ∈ (half σ b).region) (hy : y ∈ J) :
    ‖H.part σ n i (z,y)‖ ≤ H.W i * ((1/16)^n*growth s n z) := by
  simpa [major,sum_zero] using H.rem_bound n i 0 hz hy

end Packet
end Hilbert16.Transfer.Sector


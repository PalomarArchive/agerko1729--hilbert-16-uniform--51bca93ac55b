module

public import Hilbert16.Transfer.Rapid.Inverse
public import Hilbert16.Transfer.Rapid.Jet
public import Hilbert16.Transfer.Relative.Profile

@[expose] public section

/-! Residues of rapid damping define Gevrey profiles with
polynomial growth up to the boundary. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {F : Family L J} {y : Y} {C d A T : ℝ} {w : List I}
namespace Scheme
variable (P : Scheme F ω)
include P

open Relative
variable {R : Grid}

lemma rate_budget (i j : ℕ) : rate ω 1 i^(j+1)*(∑' w,F.B.weightOf w) ≤ P.budget i j := by
  unfold budget mult
  have hp := P.rate_pos i
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr P.room.le))
    (tsum_nonneg F.B.wpos)

lemma rate_price (i j : ℕ) (hd : 0 < δ) :
    rate ω δ i^(j+1)*(∑' w,F.B.weightOf w) ≤ P.budget i j / δ^span ω i j := by
  have he : rate ω δ i^(j+1) = rate ω 1 i^(j+1) / δ^span ω i j := by
    unfold rate span; rw [div_one,div_pow,div_pow,pow_mul]
  rw [he,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (P.rate_budget i j) (by positivity)

def profile (R : Grid) (i j m : ℕ) : Profile R J (P.piece i j m) (P.jet i j m) where
  C := 2*P.budget i j
  pref := mul_nonneg zero_le_two (P.budget_pos _ _)
  K := 2*P.speed
  base := mul_nonneg zero_le_two P.speed_pos.le
  hol k := P.jet_hol i j m k
  bound k _ hy := (P.jet_bound hy i j m k).trans
    (major_mono (P.budget_pos _ _) P.speed_pos.le (by linarith [P.budget_pos i j]) (by linarith [P.speed_pos]) _)
  η := 1
  pos := one_pos
  short := le_rfl
  degree := span ω i j
  disk {c v} hc {d} hd {y} hy := by
    have hu := disk hc (d := d) (by linarith [hc.positive])
    have he : Grid.width v c ≤ v/128 := by
      unfold Grid.width
      linarith [mul_le_of_le_one_right hc.pos.le hc.small.le]
    refine ⟨P.piece_hol hu hy i j m,((P.piece_bound hu hy le_rfl j m).trans (P.rate_price i j hu.pos)).trans ?_⟩
    exact div_le_div₀ (mul_nonneg zero_le_two (P.budget_pos _ _)) (by linarith [P.budget_pos i j])
      (pow_pos hc.positive _) (pow_le_pow_left₀ hc.positive.le he _)
  error {c v} hc hv {d} hd {y} hy k := by
    have hh : ‖d-c‖ ≤ 2*Grid.width v c := by linarith [hc.positive]
    have hs := P.speed_pos
    refine (P.jet_error hy i j m k (disk_contact hc hv hh)).trans ?_
    exact major_mono (mul_nonneg zero_le_two (P.budget_pos _ _)) (mul_nonneg hs.le (norm_nonneg _))
      le_rfl (by linarith [mul_le_mul_of_nonneg_left (hc.disc hh).2.2 hs.le]) k

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster


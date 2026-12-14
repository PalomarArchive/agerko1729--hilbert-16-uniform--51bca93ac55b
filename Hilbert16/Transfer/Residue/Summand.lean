module

public import Hilbert16.Transfer.Residue.Width
public import Hilbert16.Transfer.Residue.Packet
public import Hilbert16.Transfer.Residue.Filling

@[expose] public section

/-! A single normalizing power clears the principal coefficients
of all words at a given first charge. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h
open Slow

def massBound (_h : F.Small R) (n : ℕ) (w : List I) := R.factor n ^ n * (F.M^w.length/w.length.factorial)
def atom (_h : F.Small R) (n i m j : ℕ) (w : List I) (c : ℂ) :=
  c^n * part (R.charge i j) m c (L.costs w) / m.factorial

lemma massBound_pos (n : ℕ) (w : List I) : 0 < h.massBound n w := by
  have hr : 0 < R.factor n := zero_lt_one.trans_le (le_max_left _ _)
  have hm := (margin_pos _).trans_le F.B.large
  unfold massBound
  positivity

variable (hi : R.ω*i ≤ F.A*n)
include hi

lemma atom_bound (m j : ℕ) (w : List I) (hc : c ≠ 0) (ho : ‖c‖ ≤ 1)
    (he : Grid.sector c (L.costs w) (R.charge i j)) :
    AnalyticAt ℂ (h.atom n i m j w) c ∧ ‖h.atom n i m j w c‖ ≤ h.massBound n w := by
  let G := R.regularCost F.B.pos n c
  obtain ⟨ha,hb⟩ := (R.guardAngle F.B.pos h.rates h.fast w hc ho he hi).project m
  refine ⟨((analyticAt_id.pow _).mul ha).div_const,?_⟩
  have ht : 0 < (m.factorial:ℝ) := by positivity
  have hm := (margin_pos _).trans_le F.B.large
  rw [atom,norm_div,norm_mul,norm_pow,Complex.norm_natCast]
  rw [show Rates.order (L.costs w) = w.length by simp [Rates.order,Letters.costs]] at hb
  calc
    _ ≤ ‖c‖^n * (m.factorial * G.norming w.length) / m.factorial :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) ht.le
    _ = ‖c‖^n * G.norming w.length := by field_simp
    _ ≤ ‖c‖^n * (G.constant*(F.M^w.length/w.length.factorial)) :=
      mul_le_mul_of_nonneg_left (G.upper F.B.large _) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (R.regularCost_bound F.B.pos hc ho _) (by positivity)

def filled (n i m j : ℕ) (w : List I) := Taylor.fill (h.atom n i m j w)

lemma filled_disc (m j : ℕ) (w : List I) :
    Taylor.Disc (h.filled n i m j w) (R.disc L w) (h.massBound n w) :=
  Taylor.disc_fill (R.disc_pos L w) fun _ hc hz =>
    h.atom_bound hi _ _ _ hc (hz.trans (R.disc_le L w)) (R.sector_disc L w h.rates hz _)

lemma filled_vertical (m j : ℕ) (w : List I) (hc : c ≠ 0) (ho : ‖c‖ ≤ 1) (hv : Grid.vertical c) :
    ‖h.filled n i m j w c‖ ≤ h.massBound n w := by
  rw [filled,Taylor.fill_eq hc]
  exact (h.atom_bound hi _ _ _ hc ho (hv.sector hc _ _)).2

lemma filled_weight (hy : y ∈ J) (m j : ℕ) (w : List I) (hc : c ≠ 0) (ho : ‖c‖ ≤ 1) (hv : Grid.vertical c) :
    ‖F.amp w y*h.filled n i m j w c‖ ≤ R.factor n^n * F.B.weightOf w := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (h.filled_vertical hi _ _ _ hc ho hv) (norm_nonneg _)).trans ?_
  rw [massBound,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (F.amp_bound hy w) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

theorem filled_sum (hy : y ∈ J) (m j : ℕ) (hc : c ≠ 0) (ho : ‖c‖ ≤ 1) (hv : Grid.vertical c) :
    HasSum (fun w => F.amp w y*h.filled n i m j w c) (c^n*h.piece i m j (c,y)) := by
  have ht := (F.B.summable.mul_left _).of_norm_bounded fun w => h.filled_weight hi hy m j w hc ho hv
  have eq (w) : F.amp w y*h.filled n i m j w c = c^n*F.poleTerm (R.charge i j,m) w (c,y)/m.factorial := by
    rw [filled,Taylor.fill_eq hc,atom,poleTerm]; ring
  convert ht.hasSum using 1
  simp only [eq,piece,pole,tsum_div_const,tsum_mul_left,mul_div_assoc]

end Small
end Family
end Hilbert16.Transfer.Cluster


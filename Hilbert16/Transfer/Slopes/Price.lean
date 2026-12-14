module

public import Hilbert16.Transfer.Slopes.Margin

@[expose] public section

/-! Polynomial bounds on the cost of a Cauchy disk. -/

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

def basePrice (_h : F.Small R) (n : ℕ) := 1 + 2*((n:ℝ)+1)/R.ω
lemma base_one : 1 ≤ h.basePrice n := by unfold basePrice; have := R.pos; exact le_add_of_nonneg_right (by positivity)

lemma scale_bound (hd : 0 < δ) (hδ : δ ≤ 1) : h.scale n δ ≤ h.basePrice n / δ := by
  unfold scale Grid.costMore
  refine max_le ?_ (max_le ?_ ?_)
  · rw [← one_div]; exact div_le_div_of_nonneg_right h.base_one hd.le
  · exact (le_div_iff₀ hd).mpr (by simpa using hδ.trans h.base_one)
  rw [← div_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd.le

variable {v : ℝ} {d : ℂ} (hc : R.Margin c v)
include hc

lemma price_bound (hd : ‖d-c‖ ≤ 2*Grid.width v c) :
    h.price n (Grid.width v c) d ≤ 512*h.basePrice n / F.A / v := by
  have hp := F.B.pos
  have hb := (h.scale_bound (n := n) hc.positive hc.limited)
  unfold price
  calc
    _ ≤ (2*(2*‖c‖)/F.A)*(h.basePrice n / Grid.width v c) := by
      refine mul_le_mul ?_ ((Real.log_le_self (zero_le_one.trans h.scale_one)).trans hb)
        (Real.log_nonneg h.scale_one) (by positivity)
      gcongr
      exact (hc.disc hd).2.2
    _ = _ := by unfold Grid.width; have := hc.pos; have := hc.ne; field_simp; ring

lemma reserve_disk {w : ℂ} (hw : 4 ≤ R.ω*w.re)
    (hv : 1024*h.basePrice n / F.A ≤ v*w.re) (hd : ‖d-c‖ ≤ 2*Grid.width v c) :
    h.Reserve n (Grid.width v c) d w := by
  have ha := hc.disc hd
  refine ⟨ha.1,hc.positive,ha.2.1,hw,(h.price_bound hc hd).trans ?_⟩
  rw [div_le_iff₀ hc.pos]
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv]

end Small
end Family
end Hilbert16.Transfer.Cluster

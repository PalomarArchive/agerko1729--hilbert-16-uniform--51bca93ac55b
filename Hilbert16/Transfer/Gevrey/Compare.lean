module

public import Hilbert16.Transfer.Gevrey.Order

@[expose] public section

/-! Change the optimal truncation proportion. This allows
an order fixed once per coefficient column to be compared with
a common, smaller order chosen after a finite extraction budget. -/

noncomputable section

namespace Hilbert16.Transfer.Gevrey

open Set Filter Topology
open Real (smoothTransition)


variable {K C δ η X Y : ℝ} {a : ℕ → ℂ}

lemma Order.compare (H : Order K δ X) (G : Order K η X) (hC : 0 ≤ C)
    (h₁ : η*X ≤ Y) (h₂ : Y ≤ δ*X) (ha : ∀ j < upper δ X, ‖a j‖ ≤ major C (K/X) j) :
    ‖truncate (δ*X) a - sum a (⌊Y⌋₊+1)‖ ≤ 4*C*Real.exp (-(η/8)*X) := by
  have hl : lower η X ≤ ⌊Y⌋₊+1 :=
    (Nat.floor_mono (show η*X/2 ≤ Y by linarith [G.large])).trans (Nat.le_succ _)
  have hu : ⌊Y⌋₊+1 ≤ upper δ X := Nat.succ_le_succ (Nat.floor_mono h₂)
  exact (frozen hC H.nonneg (G.left.le.trans (h₁.trans h₂)) H.right.le H.ratio hl hu
    (fun j _ hj => ha j hj)).trans (mul_le_mul_of_nonneg_left G.exp (by positivity))

lemma major_div {Q z : ℂ} {j : ℕ} {d : ℝ} (hd : 0 < d) (hX : 0 < X)
    (hz : ‖z‖ ≤ major C K j) (hq : d*X ≤ ‖Q‖) :
    ‖z/Q^j‖ ≤ major C ((K/d)/X) j := by
  rw [norm_div,norm_pow]
  refine (div_le_div₀ ((norm_nonneg z).trans hz) hz (pow_pos (mul_pos hd hX) j)
    (pow_le_pow_left₀ (mul_pos hd hX).le hq _)).trans_eq ?_
  simp only [major,div_pow,mul_pow]
  ring

end Hilbert16.Transfer.Gevrey


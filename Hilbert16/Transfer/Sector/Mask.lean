module

public import Hilbert16.Transfer.Gevrey.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Multiplication under a frozen cutoff. Only terms of
high total charge can contribute a discrepancy. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}

open Gevrey
variable {u N : ℝ} {n m : ℕ}

def cut (u : ℝ) (n : ℕ) (z : ℂ) := gate u n * z

structure Mask (u : ℝ) (n : ℕ) (z : ℂ) (M : ℝ) : Prop where
  pos : 0 ≤ M
  bound : (n:ℝ) < u → ‖z‖ ≤ M*Real.exp (-(n:ℝ))

lemma masked_prod (h : ‖z‖ ≤ M*Real.exp (-(n:ℝ))) (k : ‖w‖ ≤ N*Real.exp (-(m:ℝ))) :
    ‖z*w‖ ≤ M*N*Real.exp (-(↑(n+m):ℝ)) := by
  rw [norm_mul,Nat.cast_add,neg_add,Real.exp_add,mul_mul_mul_comm]
  exact mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h)

namespace Mask
variable (h : Mask u n z M)
include h

lemma gated : ‖cut u n z‖ ≤ M*Real.exp (-(n:ℝ)) := by
  unfold cut
  by_cases hn : (n:ℝ) < u
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (gate_bound u n)).trans (h.bound hn)
  rw [gate_zero (le_of_not_gt hn),zero_mul,norm_zero]
  exact mul_nonneg h.pos (Real.exp_pos _).le

lemma small : ‖cut u n z‖ ≤ M := h.gated.trans
  (mul_le_of_le_one_right h.pos (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))))

lemma shrink (hz : ‖w‖ ≤ ‖z‖) : Mask u n w M :=
  ⟨h.pos,fun hn => hz.trans (h.bound hn)⟩

lemma scale (hv : ‖v‖ ≤ N) : Mask u n (z*v) (M*N) := by
  refine ⟨mul_nonneg h.pos ((norm_nonneg _).trans hv),fun hn => ?_⟩
  rw [norm_mul,mul_right_comm M]
  exact mul_le_mul (h.bound hn) hv (norm_nonneg _) (mul_nonneg h.pos (Real.exp_pos _).le)

lemma mul (g : Mask u m w N) : Mask u (n+m) (z*w) (M*N) :=
  ⟨mul_nonneg h.pos g.pos,fun hu => masked_prod
    (h.bound ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans_lt hu))
    (g.bound ((Nat.cast_le.mpr (Nat.le_add_left _ _)).trans_lt hu))⟩

lemma edge (hv : ‖v‖ ≤ M*Real.exp (-(n:ℝ))) (hz : (n:ℝ)+1 ≤ u → v=z) :
    ‖cut u n z-v‖ ≤ 2*M*Real.exp (1-u) := by
  have hm := h.pos
  by_cases hn : (n:ℝ)+1 ≤ u
  · simp only [cut,hz hn,gate_one hn,one_mul,sub_self,norm_zero]
    positivity
  refine (norm_sub_le _ _).trans ((add_le_add h.gated hv).trans ?_)
  rw [← two_mul,← mul_assoc]
  gcongr; linarith

lemma error (g : Mask u m w N) :
    ‖cut u (n+m) (z*w) - cut u n z*cut u m w‖ ≤ 2*(M*N)*Real.exp (1-u) := by
  refine (h.mul g).edge (masked_prod h.gated g.gated) fun hn => ?_
  rw [Nat.cast_add] at hn
  have hp := Nat.cast_nonneg (α:=ℝ) n
  have hq := Nat.cast_nonneg (α:=ℝ) m
  simp only [cut,gate_one (by linarith : (n:ℝ)+1 ≤ u),gate_one (by linarith : (m:ℝ)+1 ≤ u),one_mul]

lemma error_left (g : Mask u m w N) (hf : ‖z‖ ≤ M*Real.exp (-(n:ℝ))) :
    ‖cut u (n+m) (z*w) - z*cut u m w‖ ≤ 2*(M*N)*Real.exp (1-u) := by
  refine (h.mul g).edge (masked_prod hf g.gated) fun hn => ?_
  rw [Nat.cast_add] at hn
  have hp := Nat.cast_nonneg (α:=ℝ) n
  simp only [cut,gate_one (by linarith : (m:ℝ)+1 ≤ u),one_mul]

end Mask
end Hilbert16.Transfer.Sector


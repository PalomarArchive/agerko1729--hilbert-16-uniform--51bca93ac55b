module

public import Hilbert16.Transfer.Sector.Mask
public import Hilbert16.Transfer.Clusters.Alphabet

@[expose] public section

/-! The discrepancy in a product of two normally convergent
series, after freezing a truncation on the total charge. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}


namespace Mask
variable {I J : Type} {u : ℝ} {n : I → ℕ} {m : J → ℕ}
  {F F' : I → ℂ} {G G' : J → ℂ} {W : I → ℝ} {V : J → ℝ}

def Intact (u : ℝ) (n : ℕ) (f g : ℂ) (M : ℝ) :=
  Mask u n f M ∧ ‖g‖ ≤ M*Real.exp (-(n:ℝ)) ∧ ((n:ℝ)+1 ≤ u → g=f)

lemma cut_intact {n : ℕ} (h : Mask u n z M) : Intact u n z (cut u n z) M :=
  ⟨h,h.gated,fun hu => by simp [cut,Gevrey.gate_one hu]⟩

lemma full_intact {n : ℕ} (h : Mask u n z M) (hz : ‖z‖ ≤ M*Real.exp (-(n:ℝ))) : Intact u n z z M :=
  ⟨h,hz,fun _ => rfl⟩

lemma Intact.small {n : ℕ} (h : Intact u n z w M) : ‖w‖ ≤ M :=
  h.2.1.trans (mul_le_of_le_one_right h.1.pos (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))))

theorem pair (hf : ∀ i, Intact u (n i) (F i) (F' i) (W i))
    (hg : ∀ j, Intact u (m j) (G j) (G' j) (V j))
    (ha : HasSum F' z) (hb : HasSum G' w) (hc : HasSum W a) (hd : HasSum V b) :
    ∃ e : ℂ, ‖e‖ ≤ 2*a*b*Real.exp (1-u) ∧
      HasSum (fun x : I × J => cut u (n x.1+m x.2) (F x.1*G x.2)) (z*w+e) := by
  let A := fun x : I × J => F' x.1*G' x.2
  let E := fun x : I × J => cut u (n x.1+m x.2) (F x.1*G x.2)-A x
  let C := fun x : I × J => W x.1*V x.2
  have hC : HasSum C (a*b) := Cluster.positive_mul hc hd (fun i => (hf i).1.pos) (fun j => (hg j).1.pos)
  have hA : HasSum A (z*w) := by
    refine ha.mul hb (hC.summable.of_norm_bounded fun i => ?_)
    change ‖F' _ * G' _‖ ≤ _
    rw [norm_mul]; exact mul_le_mul (hf _).small (hg _).small (norm_nonneg _) (hf _).1.pos
  have ht (x : I × J) : ‖E x‖ ≤ 2*C x*Real.exp (1-u) := by
    obtain ⟨i,j⟩ := x
    refine ((hf i).1.mul (hg j).1).edge (masked_prod (hf i).2.1 (hg j).2.1) fun hj => ?_
    rw [Nat.cast_add] at hj
    exact congrArg₂ (· * ·) ((hf i).2.2 (by linarith [Nat.cast_nonneg (α:=ℝ) (m j)]))
      ((hg j).2.2 (by linarith [Nat.cast_nonneg (α:=ℝ) (n i)]))
  have hh := (hC.mul_left 2).mul_right (Real.exp (1-u))
  have he := (hh.summable.of_norm_bounded ht).hasSum
  exact ⟨_,(he.norm_le_of_bounded hh ht).trans_eq (by ring),(hA.add he).congr_fun (fun _ => (add_sub_cancel _ _).symm)⟩

end Mask
end Hilbert16.Transfer.Sector


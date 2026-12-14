module

public import Hilbert16.Transfer.Relative.Pull

@[expose] public section

/-! Smooth truncation and exact relative coefficients of
the truncating polynomial. -/

noncomputable section

namespace Hilbert16.Transfer.Relative

open Set Filter Topology Gevrey Slow Cluster.Residue
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {R : Grid} {F : ℂ × Y → ℂ} {H : ℕ → Y → ℂ}
  {c d : ℂ} {v : ℝ} {y : Y} {x : ℂ × Y} {C K : ℝ}

def approx (v : ℝ) (H : ℕ → Y → ℂ) (x : ℂ × Y) := truncate v (fun j => jets H j x)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma approx_terms : approx v H = terms (fun j y => gate v j*H j y) ⌈v⌉₊ := by
  funext x
  simp only [approx,truncate,Gevrey.sum,enabled,terms,jets,mul_assoc]

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma approx_diff (k : ℕ) : diff (approx v H) k = approx v (action H k) := by
  funext x
  simp only [approx_terms,diff_terms]
  have he : action (fun j y => gate v j*H j y) k = fun j y => gate v j*action H k j y := by
    funext j y
    unfold action; ring
  rw [he]

namespace Column
variable (P : Column J H) {δ X B : ℝ} (hc : ‖c‖*X ≤ B) (hy : y ∈ J)
include hc hy

lemma bound_at (hx : 0 < X) (j) : ‖jets H j (c,y)‖ ≤ major P.C (P.K*B/X) j := by
  refine (P.term hy j).trans (major_mono P.pref (mul_nonneg P.base (norm_nonneg _)) le_rfl ?_ _)
  rw [le_div_iff₀ hx,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc P.base

lemma tilt_disc (hδ : Order (P.K*(2*B)) δ X) :
    Taylor.Disc (tilt (approx (δ*X) H) (c,y)) 1 (2*P.C) := by
  refine ⟨one_pos,fun z _ => ?_,fun z hz => ?_⟩
  · rw [approx_terms]; exact terms_hol _ _
  have hh : ‖c*(1+z)‖*X ≤ 2*B := by
    have ht : ‖1+z‖ ≤ 2 := by linarith [norm_add_le (1:ℂ) z,norm_one (α := ℂ)]
    rw [norm_mul]
    linarith [mul_le_mul_of_nonneg_right ht (mul_nonneg (norm_nonneg c) hδ.size.le)]
  exact hδ.bounded P.pref (fun j _ => P.bound_at hh hy hδ.size j)

lemma compare (hδ : Order (P.K*B) δ X) {w : ℂ}
    (hw : ∀ k, ‖w-terms H k (c,y)‖ ≤ major P.C (P.K*‖c‖) k) :
    ‖w - approx (δ*X) H (c,y)‖ ≤ 5*P.C*Real.exp (-(δ/8)*X) := by
  let m := lower δ X
  have ht : m ≤ upper δ X := Nat.cast_le.mp (hδ.left.le.trans hδ.right.le)
  have hh := hδ.optimal P.pref (le_refl m) ht (fun j _ => P.bound_at hc hy hδ.size j)
  have hd := geometric P.pref hδ.nonneg hδ.ratio ht
  have he : ‖w-terms H m (c,y)‖ ≤ P.C*Real.exp (-(δ/8)*X) := calc
    _ ≤ _ := hw m
    _ ≤ major P.C (P.K*B/X) m := major_mono P.pref (mul_nonneg P.base (norm_nonneg _)) le_rfl
      ((le_div_iff₀ hδ.size).mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc P.base)) _
    _ ≤ _ := hd.trans (mul_le_mul_of_nonneg_left hδ.exp P.pref)
  change ‖approx (δ*X) H (c,y) - terms H m (c,y)‖ ≤ _ at hh
  rw [← sub_sub_sub_cancel_right w (approx (δ*X) H (c,y)) (terms H m (c,y))]
  exact (norm_sub_le _ _).trans (by linarith)

end Column
end Hilbert16.Transfer.Relative

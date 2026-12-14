module

public import Hilbert16.Transfer.Root.Proxy
public import Hilbert16.Transfer.Sector.Bound

@[expose] public section

/-! An exponentially accurate endpoint relation.
The cutoff stays fixed along the entire contour. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law
namespace Site
variable (A : Site I) (p : Twig I) {v : Twig I} {i : I}
variable {C ε μ κ : ℝ} (B : Budget A.L ε μ)
open scoped Classical
variable {W Z u : ℝ → ℂ} {a : ℂ}


def cost (κ M r : ℝ) := Real.exp (A.size r)*M*(4*(3200*tax)^2*Real.exp (1-κ))

variable {A B}
lemma Point.exp_le (h : A.Point B κ C w z) (hl : ‖A.log w‖ ≤ r) (v : ℂ) (hv : ‖v‖ ≤ ‖A.S κ w‖) :
    ‖Complex.exp v‖ ≤ Real.exp (A.size r) := by
  rw [Complex.norm_exp,Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans (hv.trans (h.S_le hl))

theorem Run.endpoint (h : A.Run B κ C W Z u a M) (hl : ∀ t ∈ Icc (0:ℝ) 1, ‖A.log (W t)‖ ≤ r) :
    ‖A.proxy κ (W 1) (Z 1)-Complex.exp (-a)*A.proxy κ (W 0) (Z 0)‖ ≤ A.cost κ M r := by
  refine damped_bound h.decay (h.continuousProxy hl) (fun _ ht => h.proxy_deriv ht) ?_
  intro t ht
  have hv := Ioo_subset_Icc_self ht
  have hp := h.atTime t hv
  have he := hp.exp_le (hl t hv) (-A.S κ (W t)) (norm_neg _).le
  have hm := h.nonneg
  rw [norm_mul,norm_mul,cost]
  exact mul_le_mul (mul_le_mul he (h.speed _ hv) (norm_nonneg _) (Real.exp_pos _).le)
    hp.defect (norm_nonneg _) (by positivity)

lemma append {x y z a b : ℂ} {M N : ℝ} (h : 0 ≤ b.re)
    (ha : ‖y-Complex.exp (-a)*x‖ ≤ M) (hb : ‖z-Complex.exp (-b)*y‖ ≤ N) :
    ‖z-Complex.exp (-(a+b))*x‖ ≤ M+N := by
  have hu : ‖Complex.exp (-b)‖ ≤ 1 := by simp [Complex.norm_exp,Real.exp_le_one_iff,h]
  rw [neg_add,Complex.exp_add,show z-Complex.exp (-a)*Complex.exp (-b)*x =
      Complex.exp (-b)*(y-Complex.exp (-a)*x)+(z-Complex.exp (-b)*y) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ hb)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans ha

theorem Point.actual (h : A.Point B κ C w z) (hl : ‖A.log w‖ ≤ r)
    (hp : ‖A.proxy κ w z-Complex.exp (-a)*A.proxy κ q Q‖ ≤ M) :
    ‖A.U κ w z-Complex.exp (-a)*Complex.exp (A.S κ w-A.S κ q)*A.U κ q Q‖ ≤
      Real.exp (A.size r)*M := by
  have he := mul_le_mul (h.exp_le hl _ le_rfl) hp (norm_nonneg _) (Real.exp_pos _).le
  rw [← norm_mul] at he
  refine le_trans (le_of_eq (congrArg norm ?_)) he
  unfold proxy
  rw [Complex.exp_sub,Complex.exp_neg (A.S κ w),Complex.exp_neg (A.S κ q),mul_sub,← mul_assoc (Complex.exp (A.S κ w)),
    mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul]
  ring

end Site
end Hilbert16.Transfer.Sector.Root


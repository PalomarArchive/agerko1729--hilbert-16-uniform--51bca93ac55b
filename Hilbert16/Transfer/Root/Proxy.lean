module

public import Hilbert16.Transfer.Root.Primitive

@[expose] public section

/-! The exponential of the primitive removes the resonant
part of the instantaneous growth rate. -/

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


def proxy (κ : ℝ) (w z : ℂ) := Complex.exp (-A.S κ w) * A.U κ w z
def termS (κ : ℝ) (v : I × Twig I) (w : ℂ) := cut κ (A.N (.force v.1 v.2)) (A.primitive v w)
def termR (κ : ℝ) (v : I × Twig I) (w : ℂ) := cut κ (A.N (.force v.1 v.2)) (A.rate v.1 v.2 w)
def size (r : ℝ) := extra A.L.s*(1+r)*(3200*tax)

variable {A B}
lemma Point.sumS (h : A.Point B κ C w z) : HasSum (fun v => A.termS κ v w) (A.S κ w) :=
  (((A.rates B).1.mul_left _).of_norm_bounded (fun v => h.primitive_bound v le_rfl)).hasSum

lemma Point.S_le (h : A.Point B κ C w z) (hl : ‖A.log w‖ ≤ r) : ‖A.S κ w‖ ≤ A.size r := by
  have hv := (norm_nonneg _).trans hl
  have hp := extra_pos A.L.pos
  exact (h.sumS.norm_le_of_bounded ((A.rates B).1.hasSum.mul_left _) (fun v => h.primitive_bound v hl)).trans
    (mul_le_mul_of_nonneg_left (A.rates B).2 (by positivity))

namespace Run
variable (h : A.Run B κ C W Z u a M)
include h

lemma rate_deriv (v : I × Twig I) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => A.termS κ v (W t)) (u t*A.termR κ v (W t)) t := by
  have hw := (h.atTime _ ht).side
  refine (((A.primitive_ode v hw).comp t (h.trace _ ht)).const_mul (Gevrey.gate κ (A.N (.force v.1 v.2)))).congr_deriv ?_
  unfold termR cut
  rw [mul_left_comm (_/_) (u t),div_mul_cancel₀ _ (A.P.nz hw)]
  ring

lemma S_deriv (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => A.S κ (W t)) (u t*A.R κ (W t)) t := by
  have hw := h.atTime _ (Ioo_subset_Icc_self ht)
  have he (v : I × Twig I) (t) (ht : t ∈ Ioo (0:ℝ) 1) :
      ‖u t*A.termR κ v (W t)‖ ≤ M*A.capRate B v := by
    have hi := Ioo_subset_Icc_self ht
    rw [norm_mul]
    exact mul_le_mul (h.speed _ hi) ((h.atTime _ hi).rate _ _).small (norm_nonneg _) h.nonneg
  have hd := hasDerivAt_tsum_of_isPreconnected ((A.rates B).1.mul_left M) isOpen_Ioo isPreconnected_Ioo
    (fun p _ ht => h.rate_deriv p (Ioo_subset_Icc_self ht)) he ht hw.sumS.summable ht
  exact hd.congr_deriv (hw.sumR.mul_left (u t)).tsum_eq

lemma proxy_deriv (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => A.proxy κ (W t) (Z t))
      (-a*A.proxy κ (W t) (Z t) + Complex.exp (-A.S κ (W t))*u t*A.error κ (W t) (Z t)) t := by
  refine ((h.S_deriv ht).neg.cexp.mul (h.derivative ht)).congr_deriv ?_
  unfold proxy
  simp only [Pi.neg_apply]
  ring

lemma continuousS (hl : ∀ t ∈ Icc (0:ℝ) 1, ‖A.log (W t)‖ ≤ r) :
    ContinuousOn (fun t => A.S κ (W t)) (Icc (0:ℝ) 1) :=
  continuousOn_tsum (fun v _ ht => (h.rate_deriv v ht).continuousAt.continuousWithinAt)
    ((A.rates B).1.mul_left _) (fun v _ ht => (h.atTime _ ht).primitive_bound v (hl _ ht))

lemma continuousProxy (hl : ∀ t ∈ Icc (0:ℝ) 1, ‖A.log (W t)‖ ≤ r) :
    ContinuousOn (fun t => A.proxy κ (W t) (Z t)) (Icc (0:ℝ) 1) :=
  (h.continuousS hl).neg.cexp.mul h.continuousU

end Run
end Site
end Hilbert16.Transfer.Sector.Root


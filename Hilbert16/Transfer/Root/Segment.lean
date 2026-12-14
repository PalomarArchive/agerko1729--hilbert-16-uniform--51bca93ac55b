module

public import Hilbert16.Transfer.Root.Balance
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-! Termwise differentiation on a segment of the contour. -/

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


structure Run (κ C : ℝ) (W Z u : ℝ → ℂ) (a : ℂ) (M : ℝ) : Prop where
  atTime : ∀ t ∈ Icc (0:ℝ) 1,A.Point B κ C (W t) (Z t)
  decay : 0 ≤ a.re
  speed : ∀ t ∈ Icc (0:ℝ) 1, ‖u t‖ ≤ M
  same : ∀ t ∈ Icc (0:ℝ) 1,u t*A.clock (W t) = -a
  trace : ∀ t ∈ Icc (0:ℝ) 1,HasDerivAt W (u t*W t) t
  ode : ∀ t ∈ Icc (0:ℝ) 1,HasDerivAt Z (-a*Z t+u t*A.RHS (W t) (Z t)) t

def variation (κ : ℝ) (a : ℂ) (W Z u : ℝ → ℂ) (p : Twig I) (t : ℝ) :=
  -a*cut κ (A.N p) (A.term p (W t) (Z t)) + u t*(cut κ (A.N p) (A.kick p (W t) (Z t)) +
    cut κ (A.N p) (A.sharp p (W t) (Z t))*A.RHS (W t) (Z t) + cut κ (A.N p) (A.delta p (W t) (Z t)))

namespace Run
variable {A B} (h : A.Run B κ C W Z u a M)
include h

lemma nonneg : 0 ≤ M := (norm_nonneg _).trans (h.speed 0 ⟨le_rfl,zero_le_one⟩)
lemma term (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => cut κ (A.N p) (A.term p (W t) (Z t))) (A.variation κ a W Z u p t) t := by
  have hw := h.atTime _ ht
  have he := h.same _ ht
  have hz : HasDerivAt Z (u t*(A.clock (W t)*Z t+A.RHS (W t) (Z t))) t := by
    rw [mul_add,← mul_assoc,he]; exact h.ode _ ht
  refine ((A.term_deriv p hw.nz hw.side (h.trace _ ht) hz).const_mul (Gevrey.gate κ (A.N p))).congr_deriv ?_
  unfold variation cut
  rw [← he]; ring

lemma bound (ht : t ∈ Icc (0:ℝ) 1) :
    ‖A.variation κ a W Z u p t‖ ≤ ‖a‖*A.cap p B+M*(A.capKick*B.W p+A.cap p B/8+A.cap p B*‖A.δ*A.q‖) := by
  have hw := h.atTime _ ht
  unfold variation
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_neg]; exact mul_le_mul_of_nonneg_left (hw.term p).small (norm_nonneg _)
  rw [norm_mul]
  refine mul_le_mul (h.speed _ ht) ((norm_add_le _ _).trans (add_le_add ?_ (hw.delta p).small)) (norm_nonneg _) h.nonneg
  refine (norm_add_le _ _).trans (add_le_add (hw.kick_le p) ?_)
  rw [norm_mul,div_eq_mul_one_div]
  exact mul_le_mul (hw.sharp p).small hw.rhs_le (norm_nonneg _) (A.cap_pos p B)

lemma continuousU : ContinuousOn (fun t => A.U κ (W t) (Z t)) (Icc (0:ℝ) 1) :=
  continuousOn_tsum (fun p _ ht => (h.term p ht).continuousAt.continuousWithinAt)
    (A.caps B) (fun p _ ht => ((h.atTime _ ht).term p).small)

theorem derivative (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => A.U κ (W t) (Z t))
      ((-a + u t*A.R κ (W t))*A.U κ (W t) (Z t)+u t*A.error κ (W t) (Z t)) t := by
  have hp := h.atTime _ (Ioo_subset_Icc_self ht)
  have hc := A.caps B
  have hh := (hc.mul_left ‖a‖).add ((((B.words.mul_left A.capKick).add (hc.div_const 8)).add
    (hc.mul_right ‖A.δ*A.q‖)).mul_left M)
  have hv := hasDerivAt_tsum_of_isPreconnected hh isOpen_Ioo isPreconnected_Ioo
    (fun p _ ht => h.term p (Ioo_subset_Icc_self ht)) (fun p _ ht => h.bound p (Ioo_subset_Icc_self ht))
    ht hp.sumU.summable ht
  refine hv.congr_deriv ?_
  have he := ((hp.sumU.mul_left (-a)).add (((hp.sumJ.add (hp.sumV.mul_right (A.RHS (W t) (Z t)))).add hp.sumT).mul_left (u t)))
  refine he.tsum_eq.trans ?_
  unfold Site.error
  ring

end Run
end Site
end Hilbert16.Transfer.Sector.Root


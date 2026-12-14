module

public import Hilbert16.Transfer.Annulus.Fault

@[expose] public section

/-! The annular first integral is constant along exact
trajectories to the accuracy of the two truncations. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical
variable {k n : ℕ} {κ ε μ : ℝ}

variable (B : Budget A.L ε μ) (j : Node I)
variable {W Z v : ℝ → ℂ}

structure Run (κ : ℝ) (W Z v : ℝ → ℂ) (M : ℝ) : Prop where
  point : ∀ t∈Icc (0:ℝ) 1, A.Point B κ (W t) (Z t)
  speed : ∀ t∈Icc (0:ℝ) 1, ‖v t‖ ≤ M
  trace : ∀ t∈Icc (0:ℝ) 1, HasDerivAt W (v t) t
  ode : ∀ t∈Icc (0:ℝ) 1, HasDerivAt Z (v t*A.RHS (W t) (Z t)) t

def proxy (k : ℕ) (κ : ℝ) (W Z : ℝ → ℂ) (t : ℝ) :=
  Z t + ∑' j,A.entries k κ (W t) (Z t) j

namespace Run
variable {A B} (h : A.Run B κ W Z v M) (k : ℕ)
include h

lemma pos : 0 ≤ M := (norm_nonneg _).trans (h.speed _ ⟨le_rfl,zero_le_one⟩)

lemma eq (ht : t∈Icc (0:ℝ) 1) : A.proxy k κ W Z t=A.U k κ (W t) (Z t) := by
  rw [proxy,((h.point t ht).values k).tsum_eq]; ring

lemma entry (ht : t∈Icc (0:ℝ) 1) :
    HasDerivAt (fun t => A.entries k κ (W t) (Z t) j)
      (v t*(A.rates k κ (W t) (Z t) j-A.after k κ (W t) (Z t) j)) t :=
  A.packet_deriv j.1 j.2 k κ (h.point t ht).toRange.qne (h.point t ht).side (h.trace t ht) (h.ode t ht)

lemma bound (ht : t∈Icc (0:ℝ) 1) :
    ‖v t*(A.rates k κ (W t) (Z t) j-A.after k κ (W t) (Z t) j)‖ ≤ M*(6*A.pairCap B k j+A.fee B k j) := by
  rw [norm_mul]
  exact mul_le_mul (h.speed t ht) ((norm_sub_le _ _).trans
    (add_le_add ((h.point t ht).rates j k) ((h.point t ht).after j k))) (norm_nonneg _) h.pos

lemma continuous : ContinuousOn (A.proxy k κ W Z) (Icc 0 1) := by
  refine ContinuousOn.add (fun t ht => (h.ode t ht).continuousAt.continuousWithinAt) ?_
  exact continuousOn_tsum (fun j _ ht => (h.entry j k ht).continuousAt.continuousWithinAt)
    (A.pairs B) (fun j _ ht => (h.point _ ht).entries j k)

lemma derivative (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (A.proxy k κ W Z) (v t*A.error k κ (W t) (Z t)) t := by
  have hm := (((A.pairs (k:=k) B).mul_left 6).add (A.fees (k:=k) B)).mul_left M
  have hp := h.point _ (Ioo_subset_Icc_self ht)
  have hv := hasDerivAt_tsum_of_isPreconnected hm isOpen_Ioo isPreconnected_Ioo
    (fun j _ ht => h.entry j k (Ioo_subset_Icc_self ht)) (fun j _ ht => h.bound j k (Ioo_subset_Icc_self ht))
    ht (hp.values k).summable ht
  refine ((h.ode _ (Ioo_subset_Icc_self ht)).add hv).congr_deriv ?_
  rw [((hp.currents k).mul_left _).tsum_eq]
  ring

theorem endpoint : ‖A.U k κ (W 1) (Z 1)-A.U k κ (W 0) (Z 0)‖ ≤ M*A.margin B k κ := by
  rw [← h.eq k ⟨zero_le_one,le_rfl⟩,← h.eq k ⟨le_rfl,zero_le_one⟩]
  refine distance_bound (h.continuous k) (fun t ht => ⟨_,h.derivative k ht,?_⟩)
  rw [norm_mul]
  exact mul_le_mul (h.speed t (Ioo_subset_Icc_self ht)) ((h.point t (Ioo_subset_Icc_self ht)).defect k) (norm_nonneg _) h.pos

end Run
end Site
end Hilbert16.Transfer.Sector.Annulus

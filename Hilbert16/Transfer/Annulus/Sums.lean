module

public import Hilbert16.Transfer.Annulus.Occupied
public import Hilbert16.Transfer.Annulus.Groups

@[expose] public section

/-! Regrouping the transport series and its first variation. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical
variable {k n : ℕ} {κ ε μ : ℝ}

variable (B : Budget A.L ε μ) (j : Node I)

def pairCap (k : ℕ) (j : Node I) := A.cap B k (path false j)+A.cap B k (path true j)
def fee (k : ℕ) (j : Node I) := (64*A.cap B k j.1)*B.charge j.2

lemma pairs : Summable (A.pairCap B k) :=
  ((A.caps B).comp_injective (path_injective false)).add ((A.caps B).comp_injective (path_injective true))
lemma fees : Summable (A.fee B k) :=
  ((A.caps B).mul_left _).mul_of_nonneg B.charges (fun p => mul_nonneg (by norm_num) (A.cap_pos p B)) B.charge_nonneg

def entries (A : Site I) (k : ℕ) (κ : ℝ) (w z : ℂ) (j : Node I) :=
  A.packet k κ (fun p => A.term p w z) j.1 j.2
def rates (A : Site I) (k : ℕ) (κ : ℝ) (w z : ℂ) (j : Node I) :=
  A.packet k κ (fun p => A.variation p w z (A.RHS w z)) j.1 j.2
def before (A : Site I) (k : ℕ) (κ : ℝ) (w z : ℂ) (j : Node I) := A.gate k κ j.1 * A.incoming j.1 j.2 w z
def after (A : Site I) (k : ℕ) (κ : ℝ) (w z : ℂ) (j : Node I) := A.front k κ j.1 j.2 * A.incoming j.1 j.2 w z
def error (A : Site I) (k : ℕ) (κ : ℝ) (w z : ℂ) := ∑' j : Node I,A.fault k κ j.1 j.2 w z

namespace Point
variable {A B} (h : A.Point B κ w z) (k : ℕ)
include h

lemma entries : ‖A.entries k κ w z j‖ ≤ A.pairCap B k j := by
  rw [Site.entries,packet_eq]
  exact (norm_add_le _ _).trans (add_le_add (h.term _ k) (h.term _ k))
lemma rates : ‖A.rates k κ w z j‖ ≤ 6*A.pairCap B k j := by
  rw [Site.rates,packet_eq,pairCap,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h.varied _ k) (h.varied _ k))
lemma before : ‖A.before k κ w z j‖ ≤ A.fee B k j := h.received _ _ _ _ (.inl rfl)
lemma after : ‖A.after k κ w z j‖ ≤ A.fee B k j := h.received _ _ _ _ (.inr rfl)

lemma values : HasSum (A.entries k κ w z) (A.U k κ w z-z) := by
  have hh := A.packets k κ _ ((A.caps B).of_norm_bounded (fun p => h.term p k))
  rw [A.origin k κ h.first,term_empty,one_mul] at hh
  exact hh

lemma currents : HasSum (fun j => A.rates k κ w z j-A.after k κ w z j) (A.error k κ w z-A.RHS w z) := by
  have hb := (A.fees B).of_norm_bounded (fun j => h.before j k)
  have ha := (A.fees B).of_norm_bounded (fun j => h.after j k)
  have hg := (A.caps B).mul_left 6 |>.of_norm_bounded (fun p => h.varied p k)
  have hv := A.packets k κ _ hg
  rw [A.origin k κ h.first,variation_empty,one_mul] at hv
  have ht : (∑' j,A.before k κ w z j) = ∑' p,A.gate k κ p*A.variation p w z (A.RHS w z) := by
    rw [hb.tsum_prod]
    exact tsum_congr (fun p => ((A.allIn (B.sums.of_norm_bounded h.force) p).mul_left (A.gate k κ p)).tsum_eq)
  have he : A.error k κ w z = (∑' j,A.before k κ w z j) - ∑' j,A.after k κ w z j := by
    rw [← hb.tsum_sub ha]
    unfold error Site.before Site.after fault; simp only [sub_mul]
  rw [he,ht,sub_right_comm]
  exact hv.sub ha.hasSum

end Point
end Site
end Hilbert16.Transfer.Sector.Annulus

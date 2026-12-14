module

public import Hilbert16.Transfer.Annulus.Terms
public import Hilbert16.Transfer.Annulus.Window

@[expose] public section

/-! The same summable word cap bounds the attenuated endpoint
terms and the derivatives of the primitive pairs. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical
variable {k n : ℕ} {κ ε μ : ℝ}

variable (B : Budget A.L ε μ)
namespace Point
variable {A B} (h : A.Point B κ w z) {l r : ℕ}
include h

lemma state_bound (hi : A.Inside k κ p) (hn : n ≤ logs p) :
    big A p w n ≤ light (ε:=ε) p*A.cap B k p := by
  have hv := hn.trans (A.L.finite_budget p hi.1 k hi.2.1).2.2.1
  have hu := h.mask p hi.1 hi.2.1 (Saving.zero _ _) hv hi.2.2
  simp only [save,Nat.cast_zero,zero_mul,zero_add,mul_zero] at hu
  have hl := A.L.length_one p
  exact (le_mul_of_one_le_right (by unfold big; positivity)
    (Real.one_le_exp (Nat.cast_nonneg _))).trans hu

lemma big_le (hi : A.Inside k κ p) (hn : n ≤ logs p) : big A p w n ≤ A.cap B k p :=
  (h.state_bound p hi hn).trans (mul_le_of_le_one_left (A.cap_pos p B) (h.light_bounds p).2)

lemma simple (hi : A.Inside k κ p) : ‖A.term p w z‖ ≤ light (ε:=ε) p*A.cap B k p :=
  ((le_mul_of_one_le_left (norm_nonneg _) (A.L.length_one p)).trans (h.term_le p)).trans (h.state_bound p hi le_rfl)

lemma control (hi : A.Inside k κ p) :
    ‖A.sharp p w z‖ ≤ A.cap B k p ∧ ‖A.bend p w z‖ ≤ 4*A.cap B k p ∧ ‖A.lower p w z‖ ≤ A.cap B k p :=
  ⟨(h.sharp_le p).trans (h.big_le p hi le_rfl),
    (h.bend_le p).trans (mul_le_mul_of_nonneg_left (h.big_le p hi le_rfl) (by norm_num)),
    (h.lower_le p).trans (h.big_le p hi (Nat.sub_le _ _))⟩

lemma variation (hi : A.Inside k κ p) : ‖A.variation p w z (A.RHS w z)‖ ≤ 6*A.cap B k p := by
  obtain ⟨ha,hb,hc⟩ := h.control p hi
  unfold Site.variation
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hc)).trans ?_
  rw [norm_mul]
  linarith [mul_le_mul ha h.rhs (norm_nonneg _) (A.cap_pos p B),A.cap_pos (k:=k) p B]

lemma incoming (hi : A.Inside k κ p) : ‖A.incoming p u w z‖ ≤ (64*A.cap B k p)*B.charge u := by
  obtain ⟨ha,hb,hc⟩ := h.control p hi
  have ht := A.cap_pos (k:=k) p B
  cases u with
  | add i =>
    rw [Site.incoming,norm_mul,Budget.charge]
    refine (mul_le_mul ha (h.force i) (norm_nonneg _) ht).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (B.nonneg _)
  | bend => simp only [Site.incoming,Budget.charge]; linarith
  | lower => simp only [Site.incoming,Budget.charge]; linarith

omit h in
lemma aware {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ 1) (hb : a ≠ 0 → ‖b‖ ≤ r) (hr : 0 ≤ r) :
    ‖a*b‖ ≤ r := by
  by_cases h : a=0
  · simpa [h] using hr
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hb h)

lemma active_term (k : ℕ) : ‖A.gate k κ p*A.term p w z‖ ≤ light (ε:=ε) p*A.cap B k p :=
  aware (A.gate_small _ _ _) (fun hn => h.simple p (A.inside _ _ _ hn))
    (mul_nonneg (h.light_bounds p).1 (A.cap_pos p B))
lemma term (k : ℕ) : ‖A.gate k κ p*A.term p w z‖ ≤ A.cap B k p :=
  (h.active_term p k).trans (mul_le_of_le_one_left (A.cap_pos p B) (h.light_bounds p).2)
lemma varied (k : ℕ) : ‖A.gate k κ p*A.variation p w z (A.RHS w z)‖ ≤ 6*A.cap B k p :=
  aware (A.gate_small _ _ _) (fun hn => h.variation p (A.inside _ _ _ hn))
    (mul_nonneg (by norm_num) (A.cap_pos p B))
lemma received (k : ℕ) (a : ℂ) (ha : a=A.gate k κ p ∨ a=A.front k κ p u) :
    ‖a*A.incoming p u w z‖ ≤ (64*A.cap B k p)*B.charge u := by
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (A.cap_pos (k:=k) p B)) (B.charge_nonneg u)
  rcases ha with rfl|rfl
  · exact aware (A.gate_small _ _ _) (fun hl => h.incoming p u (A.inside _ _ _ hl)) hn
  exact aware (A.gate_small _ _ _) (fun hl => h.incoming p u (A.tail _ _ _ _ _ (A.inside _ _ _ hl))) hn

end Point
end Site
end Hilbert16.Transfer.Sector.Annulus

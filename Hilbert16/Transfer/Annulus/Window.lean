module

public import Hilbert16.Transfer.Annulus.Index

@[expose] public section

/-! Joint truncation by common fast charge and by the
smoothed slow index. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical
variable (k : ℕ) (κ : ℝ)

def gate (A : Site I) (k : ℕ) (κ : ℝ) (p : Path I) :=
  if A.L.Good p ∧ (A.L.level p).common ≤ k then Gevrey.gate κ (A.L.index p) else 0

lemma gate_small : ‖A.gate k κ p‖ ≤ 1 := by
  unfold gate; split_ifs
  · exact Gevrey.gate_bound _ _
  simp

def Inside (A : Site I) (k : ℕ) (κ : ℝ) (p : Path I) :=
  A.L.Good p ∧ (A.L.level p).common ≤ k ∧ (A.L.index p:ℝ) < κ

lemma inside (h : A.gate k κ p ≠ 0) : A.Inside k κ p := by
  unfold gate at h
  split_ifs at h with hh
  · exact ⟨hh.1,hh.2,lt_of_not_ge (fun h₁ => h (Gevrey.gate_zero h₁))⟩
  exact (h rfl).elim

lemma tail (h : A.Inside k κ ((u,o)::p)) : A.Inside k κ p := by
  have hc := (A.L.level p).common_plus (A.L.gain (A.L.level p) u)
  exact ⟨h.1.1,(Nat.le_add_right _ _).trans (hc.trans h.2.1),
    (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans_lt h.2.2⟩

abbrev front (A : Site I) (k : ℕ) (κ : ℝ) (p : Path I) (u : Act I) := A.gate k κ ((u,false)::p)
def packet (A : Site I) (k : ℕ) (κ : ℝ) (f : Path I → ℂ) (p : Path I) (u : Act I) :=
  A.front k κ p u*A.mix p u f

lemma packet_eq (f : Path I → ℂ) :
    A.packet k κ f p u = A.gate k κ ((u,false)::p)*f ((u,false)::p) +
      A.gate k κ ((u,true)::p)*f ((u,true)::p) := by
  unfold packet front mix gate
  simp only [Law.Good,Law.level,Law.index,Bool.false_eq_true,false_implies,true_implies,and_true]
  by_cases h : (A.L.next p u).balanced <;> simp [h,mul_add]

lemma index_add : A.L.index ((.add i,o)::p) = A.L.index p+(A.L.pitch i).high := by
  simp only [Law.index,Law.level,Law.gain]; split_ifs <;> rfl
lemma common_add : (A.L.level ((.add i,o)::p)).common = ((A.L.level p).plus (A.L.pitch i)).common := by
  simp only [Law.level,Law.gain]; split_ifs <;> rfl

lemma same {u : Act I} (h : A.L.legal p u) (hn : ∀ i, u≠.add i) : A.front k κ p u = A.gate k κ p := by
  simp only [front,gate,Law.Good,Bool.false_eq_true,false_implies,and_true,h]
  cases u with
  | add i => exact (hn i rfl).elim
  | bend => rfl
  | lower => by_cases hh : (A.L.level p).balanced <;> simp only [Law.index,Law.level,Law.gain,hh,↓reduceIte] <;> rfl

lemma origin (h : 1 ≤ κ) : A.gate k κ [] = 1 := by
  simp only [gate,Law.Good,Law.level,Charge.common,min_self,Nat.zero_le,and_self,↓reduceIte,Law.index]
  exact Gevrey.gate_one (by simpa using h)

def U (A : Site I) (k : ℕ) (κ : ℝ) (w z : ℂ) := ∑' p,A.gate k κ p*A.term p w z
def fault (A : Site I) (k : ℕ) (κ : ℝ) (p : Path I) (u : Act I) (w z : ℂ) :=
  (A.gate k κ p-A.front k κ p u)*A.incoming p u w z

lemma fault_zero (hn : ∀ i,u≠.add i) : A.fault k κ p u w z=0 := by
  by_cases h : A.L.legal p u
  · rw [fault,A.same p k κ h hn,sub_self,zero_mul]
  rw [fault,A.invalid p u h,mul_zero]

lemma packet_deriv (hq : A.q ≠ 0) {W Z : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (ht : W t ∈ A.P.region) (hw : HasDerivAt W a t) (hz : HasDerivAt Z (a*b) t) :
    HasDerivAt (fun t => A.packet k κ (fun l => A.term l (W t) (Z t)) p u)
      (a*(A.packet k κ (fun l => A.variation l (W t) (Z t) b) p u -
        A.front k κ p u * A.incoming p u (W t) (Z t))) t := by
  by_cases hv : A.front k κ p u=0
  · simp only [packet,hv,zero_mul,sub_self,mul_zero]
    exact hasDerivAt_const _ _
  have h := (A.inside _ k κ hv).1.2.1
  exact ((A.derivative p u h hq ht hw hz).const_mul _).congr_deriv (by unfold packet; ring)

end Site
end Hilbert16.Transfer.Sector.Annulus

module

public import Hilbert16.Transfer.Annulus.Sums
public import Hilbert16.Transfer.Annulus.Pooling

@[expose] public section

/-! Exponential remainder with an ordinary polynomial loss at
each fixed order. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical
variable {k n : ℕ} {κ ε μ : ℝ}

variable (B : Budget A.L ε μ) (j : Node I)

def decay (k : ℕ) (κ : ℝ) := Real.exp (extra A.G (k+1)*A.size - A.aim k κ)
def margin (k : ℕ) (κ : ℝ) := 4*A.allowance B (k+1)*A.decay k κ
lemma margin_pos (k : ℕ) : 0 < A.margin B k κ := by have := A.allowance_pos B (k+1); unfold margin decay; positivity

namespace Point
variable {A B} (h : A.Point B κ w z) (k : ℕ)
include h

lemma pooled (hi : A.Inside k κ p) (he : A.Enough k κ w (A.L.level p) (A.L.pitch i)) :
    ‖A.sharp p w z*A.drive i w z‖ ≤ A.decay k κ*A.cap B (k+1) p*B.V i := by
  obtain ⟨l,r,u,v,hs,ht,hx⟩ := he
  let a := A.save w l r + A.L.index p
  let b := A.save w u v + (A.L.pitch i).high
  let c := extra A.G (k+1)*A.size
  have hf := h.drive i ht
  have hv := h.mask p hi.1 (hi.2.1.trans (Nat.le_succ k)) hs
    ((A.L.finite_budget p hi.1 k hi.2.1).2.2.1.trans (Nat.le_succ k)) hi.2.2
  have hp := A.cap_pos (k:=k+1) p B
  have hy : ‖A.sharp p w z‖*Real.exp a ≤ A.cap B (k+1) p :=
    (mul_le_mul_of_nonneg_right (h.sharp_le _) (Real.exp_pos _).le).trans (hv.trans
      (mul_le_of_le_one_left hp (h.light_bounds p).2))
  have hz : ‖A.drive i w z‖*Real.exp b ≤ Real.exp c*B.V i :=
    hf.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le B.small) (B.nonneg _))
  rw [norm_mul,decay,Real.exp_sub,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by positivity)).trans ?_
  change _ * Real.exp (a+b) ≤ Real.exp c*_ * _
  rw [Real.exp_add]
  linarith only [mul_le_mul hy hz (by positivity) hp]

lemma fault : ‖A.fault k κ p u w z‖ ≤ 2*A.decay k κ*A.cap B (k+1) p*B.charge u := by
  have hp := A.cap_pos (k:=k+1) p B
  have he := B.charge_nonneg u
  have hd : 0 < A.decay k κ := Real.exp_pos _
  cases u with
  | bend | lower => rw [fault_zero _ _ _ _ _ (by simp),norm_zero]; positivity
  | add i =>
    by_cases hu : A.gate k κ p=A.front k κ p (.add i)
    · rw [Site.fault,hu,sub_self,zero_mul,norm_zero]; positivity
    obtain ⟨h₁,h₂⟩ := A.mismatch (w:=w) p i k κ hu
    have hb : ‖A.gate k κ p-A.front k κ p (.add i)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [A.gate_small p k κ,show ‖A.front k κ p (.add i)‖ ≤ 1 from A.gate_small _ _ _])
    rw [Site.fault,norm_mul,Site.incoming,Budget.charge]
    exact (mul_le_mul hb (h.pooled p i k h₁ h₂) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem defect : ‖A.error k κ w z‖ ≤ A.margin B k κ := by
  have hs : HasSum B.charge ((1/16:ℝ)+(1/16+∑' i,B.V i)) := by
    apply (symbol I).hasSum_iff.mp
    exact HasSum.sum (by simp [symbol,Budget.charge,comp_def]) (HasSum.sum (by simp [symbol,Budget.charge,comp_def]) B.sums.hasSum)
  have hd : 0 ≤ 2*A.decay k κ := by unfold decay; positivity
  have ha := ((A.caps (k:=k+1) B).hasSum.mul_left (2*A.decay k κ))
  have hp := Cluster.positive_mul ha hs (fun p => mul_nonneg hd (A.cap_pos p B)) B.charge_nonneg
  have hv (j : Node I) := h.fault j.1 j.2 k
  refine ((hp.summable.of_norm_bounded hv).hasSum.norm_le_of_bounded hp hv).trans ?_
  have ht : 0 ≤ ∑' p,A.cap B (k+1) p := tsum_nonneg fun p => A.cap_pos p B
  refine (mul_le_of_le_one_right (mul_nonneg hd ht) (by linarith [B.bound])).trans ?_
  exact (mul_le_mul_of_nonneg_left (A.total B) hd).trans_eq (by unfold margin; ring)

end Point
end Site
end Hilbert16.Transfer.Sector.Annulus

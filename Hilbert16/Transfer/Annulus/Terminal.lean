module

public import Hilbert16.Transfer.Annulus.Segment

@[expose] public section

/-! At the inner or outer endpoint the opposite charge
becomes an exponentially small variable. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical
variable {k n : ℕ} {κ ε μ : ℝ}

variable (B : Budget A.L ε μ) (out : Bool)

def edge (c : Charge) (out : Bool) := if out then c.left else c.right
lemma common_le (c : Charge) : c.common ≤ edge c out := by cases out <;> simp [Charge.common,edge]
def atEnd (A : Site I) (out : Bool) (w : ℂ) := A.clock w = if out then A.Q else A.q
def energy := Complex.exp (-A.G.s*(A.Q-A.q))
def valueAt (out : Bool) (k : ℕ) (κ : ℝ) (w z : ℂ) (p : Path I) :=
  if edge (A.L.level p) out ≤ k then A.gate k κ p*A.term p w z else 0
def V (out : Bool) (k : ℕ) (κ : ℝ) (w z : ℂ) := ∑' p,A.valueAt out k κ w z p

lemma energy_eq (h : A.atEnd out w) (c : Charge) : A.phase c w=A.energy^(edge c out) := by
  unfold phase energy edge; rw [h,← Complex.exp_nat_mul]
  cases out <;> simp only [Bool.false_eq_true,↓reduceIte] <;> congr 1 <;> ring

lemma terminal_save (h : A.atEnd out w) (c : Charge) (hk : k < edge c out) :
    ∃ a b, Saving c (k+1) a b ∧ A.aim k κ ≤ A.save w a b := by
  cases out
  · refine ⟨0,k+1,⟨by omega,hk,by omega,le_rfl⟩,le_trans (min_le_right _ _) ?_⟩
    simp [save,dist,show A.clock w=A.q from h,mul_assoc]
  refine ⟨k+1,0,⟨hk,by omega,le_rfl,by omega⟩,le_trans (min_le_right _ _) ?_⟩
  simp [save,dist,show A.clock w=A.Q from h,mul_assoc]

namespace Point
variable {A B} (h : A.Point B κ w z) (k : ℕ)
include h

lemma picked : ‖A.valueAt out k κ w z p‖ ≤ light (ε:=ε) p*A.cap B k p := by
  unfold valueAt; split_ifs
  · exact h.active_term p k
  rw [norm_zero]; exact mul_nonneg (h.light_bounds p).1 (A.cap_pos p B)

lemma sumV : HasSum (A.valueAt out k κ w z) (A.V out k κ w z) :=
  ((A.caps B).of_norm_bounded (fun p => (h.picked p out k).trans
    (mul_le_of_le_one_left (A.cap_pos p B) (h.light_bounds p).2))).hasSum

lemma deviation : ‖A.V out 0 κ w z-z‖ ≤ ε*(2*A.L.priceK 0) := by
  have ht := (h.sumV out 0).sub (hasSum_ite_eq ([]:Path I) z)
  have hs := (A.caps (k:=0) B).hasSum.mul_left ε
  refine (ht.norm_le_of_bounded hs ?_).trans ?_
  · intro p
    by_cases he : p=[]
    · subst p
      simp [valueAt,edge,Law.level,A.origin 0 κ h.first]
      exact mul_nonneg B.pos.le (A.cap_pos [] B)
    simpa [light,he] using h.picked p out 0
  simpa [allowance,extra] using mul_le_mul_of_nonneg_left (A.total (k:=0) B) B.pos.le

lemma lost (he : A.atEnd out w) :
    ‖A.gate k κ p*A.term p w z - A.valueAt out k κ w z p‖ ≤ A.decay k κ*A.cap B (k+1) p := by
  have hp := A.cap_pos (k:=k+1) p B
  have hd : 0 ≤ A.decay k κ := (Real.exp_pos _).le
  unfold valueAt; split_ifs with hu
  · rw [sub_self,norm_zero]; positivity
  rw [sub_zero]
  refine aware (A.gate_small _ _ _) ?_ (mul_nonneg hd hp)
  intro ht
  have hi := A.inside _ _ _ ht
  obtain ⟨a,b,hs,hv⟩ := A.terminal_save (κ:=κ) out he _ (lt_of_not_ge hu)
  have hn := h.mask p hi.1 (hi.2.1.trans (Nat.le_succ k)) hs
    ((A.L.finite_budget p hi.1 k hi.2.1).2.2.1.trans (Nat.le_succ k)) hi.2.2
  have hl := (le_mul_of_one_le_left (norm_nonneg _) (A.L.length_one p)).trans (h.term_le p)
  have hh : ‖A.term p w z‖*Real.exp (A.aim k κ) ≤ A.cap B (k+1) p := by
    refine le_trans ?_ (hn.trans (mul_le_of_le_one_left hp (h.light_bounds p).2))
    exact mul_le_mul hl (Real.exp_le_exp.mpr (hv.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))))
      (Real.exp_pos _).le ((norm_nonneg _).trans hl)
  rw [decay,Real.exp_sub,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _)]
  exact hh.trans (le_mul_of_one_le_left hp (Real.one_le_exp (mul_nonneg (extra_nonneg _ _) (zero_le_one.trans h.toRange.wide))))

theorem terminal (he : A.atEnd out w) : ‖A.U k κ w z-A.V out k κ w z‖ ≤ A.margin B k κ := by
  have hs := ((A.caps B).of_norm_bounded (fun p => h.term p k)).hasSum.sub (h.sumV out k)
  have ht := (A.caps (k:=k+1) B).hasSum.mul_left (A.decay k κ)
  refine (hs.norm_le_of_bounded ht (fun p => h.lost p out k he)).trans ?_
  have hd : 0 ≤ A.decay k κ := (Real.exp_pos _).le
  unfold margin
  linarith [mul_le_mul_of_nonneg_left (A.total (k:=k+1) B) hd,mul_nonneg hd (A.allowance_pos B (k+1)).le]

end Point
end Site
end Hilbert16.Transfer.Sector.Annulus

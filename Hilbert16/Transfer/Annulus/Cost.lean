module

public import Hilbert16.Transfer.Annulus.Parameter

@[expose] public section

/-! Once enough active letters have entered a fixed common
charge, the inverse gains the reciprocal of the word length. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Law
variable (L : Law I) (p : Path I) (u : Act I) (o : Bool) (i : I)

def length (p : Path I) := 1+(L.extent p:ℝ)
lemma length_one : 1 ≤ L.length p := by unfold length; simp
lemma length_up : L.length p ≤ L.length ((u,o)::p) := by simp [length,extent]

lemma counts : orders p ≤ L.extent p ∧ logs p ≤ L.extent p := by
  have h := L.bounds p
  have hv := L.size p
  have hu : logs p ≤ p.length := by
    clear h hv
    induction p with
    | nil => simp [logs]
    | cons j p ih =>
      obtain ⟨u,o⟩ := j
      cases u <;> cases o <;> simp only [logs,logBase,Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega
  omega

lemma bend_cost (hp : L.legal p .bend) : L.costAt p .bend ≤ L.scale := by
  have hn := mt (L.balance_bend p).mp hp
  have hc := L.G.pos.trans_le (L.G.gap _ hn)
  have he : L.G.speed (L.next p .bend)=L.G.speed (L.level p) := rfl
  rw [costAt,Grid.price,ite_eq_right hn,mult,abs_neg,← he,mul_comm 6,← mul_assoc,div_mul_cancel₀ _ hc.ne']
  refine le_trans ?_ L.scales.2.1
  rw [le_div_iff₀ L.G.pos]
  nlinarith [L.G.small,Root.Law.tax_one]

lemma basic_cost (hm : |L.mult p u| ≤ L.length p) :
    L.costAt p u ≤ L.scale * L.length ((u,o)::p)^2 := by
  have hs := L.scales.1
  have hb := L.length_one ((u,o)::p)
  have ht : 6*L.G.price (L.next p u) ≤ L.scale * L.length ((u,o)::p) := by
    by_cases h : (L.next p u).balanced
    · exact L.balanced_price p u o h
    exact (L.basic_price p u h).trans (le_mul_of_one_le_right (by linarith) hb)
  rw [costAt,← mul_assoc,mul_comm _ 6,pow_two,← mul_assoc]
  exact mul_le_mul ht (hm.trans (L.length_up p u o)) (abs_nonneg _) (by positivity)

lemma low_mult : |L.mult p .lower| ≤ L.length p := by
  rw [mult,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.cast_le.mpr (L.counts p).2).trans (le_add_of_nonneg_left zero_le_one)

lemma add_mult : |L.mult p (.add i)| ≤ L.length p := by
  rw [mult,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),length]
  exact_mod_cast (L.size p).2.1

lemma big_price (k : ℕ) (hk : (L.next p u).common ≤ k)
    (hn : 4*k < orders ((u,o)::p)) :
    6*L.G.price (L.next p u) * orders ((u,o)::p) ≤ L.scale := by
  let c := L.next p u
  let n := orders ((u,o)::p)
  have hu : (n:ℝ) ≤ c.count := Nat.cast_le.mpr (L.bounds ((u,o)::p)).2.2.1
  have hv : 4*(c.common:ℝ) < n := by exact_mod_cast (show 4*c.common < n by unfold c n; omega)
  have hi : (n:ℝ) < 2*|(c.right:ℝ)-c.left| := by linarith [c.balance]
  have hc : ¬c.balanced := by
    intro hh
    rw [show c.left=c.right from hh,sub_self,abs_zero] at hi
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp := L.G.pos.trans_le (L.G.gap c hc)
  have hL := Root.Law.tax_one
  refine le_trans ?_ L.scales.2.1
  change 6*L.G.price c*n ≤ _
  rw [Grid.price,ite_eq_right hc,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ hp L.G.pos,
    Grid.speed,abs_mul,abs_of_pos L.G.pos]
  have := L.G.pos
  linarith only [mul_le_mul_of_nonneg_left hi.le (show 0 ≤ Root.Law.tax*L.G.s by positivity)]

lemma big_cost (k : ℕ) (hk : (L.next p (.add i)).common ≤ k) (hn : 4*k < orders p+1) :
    L.costAt p (.add i) ≤ L.scale*(L.length ((.add i,o)::p)/(orders p+1)) := by
  have he := L.big_price p (.add i) o k hk hn
  simp only [orders,Nat.cast_succ] at he
  rw [costAt,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have ha := (L.add_mult p i).trans (L.length_up p (.add i) o)
  linarith only [mul_le_mul he ha (abs_nonneg _) (zero_le_one.trans L.scales.1)]

end Law
end Hilbert16.Transfer.Sector.Annulus

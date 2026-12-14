module

public import Hilbert16.Transfer.Annulus.Path

@[expose] public section

/-! At fixed common charge only finitely many resonances,
logarithmic corrections, and ordinary powers can occur. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Law
variable (L : Law I) (p : Path I) (u : Act I) (o : Bool) (i : I)

lemma bounds : let c := L.level p
    c.a ≤ 2*L.G.K*c.left ∧ c.b ≤ 2*L.G.K*c.right ∧
    orders p ≤ c.count ∧ c.up ≤ c.common ∧ c.down ≤ drops p := by
  induction p with
  | nil => simp [level,orders,Charge.count,drops,Charge.common]
  | cons j p ih =>
    obtain ⟨u,o⟩ := j
    cases u with
    | bend => simpa [level,gain,Charge.plus,orders,Charge.count,Charge.common,drops] using ih
    | lower =>
      simp only [level,gain,orders,drops]
      split_ifs <;> simp only [Charge.plus,Charge.count,Charge.common,add_zero] at ih ⊢ <;> omega
    | add i =>
      have h := L.pos i
      have h₁ := L.first i
      have h₂ := L.last i
      simp only [level,gain,orders,drops]
      split_ifs with he <;>
        simp only [Charge.plus,Charge.balanced,Charge.count,Charge.common,mul_add,L.noUp,L.noDown,add_zero] at h he ih ⊢ <;> omega

def credit (p : Path I) := if plain p ∧ L.balanced p then (1:ℕ) else 0

lemma credits (hp : L.Good p) : logs p+drops p+L.credit p ≤ (L.level p).up := by
  induction p with
  | nil => simp [logs,drops,credit,plain,level]
  | cons j p ih =>
    obtain ⟨u,o⟩ := j
    obtain ⟨hp,hl,ho⟩ := hp
    specialize ih hp
    change logs ((u,o)::p)+drops ((u,o)::p)+(if (!o)=true ∧ (L.next p u).balanced then 1 else 0) ≤
      (L.next p u).up
    cases u with
    | bend =>
      have hn : ¬(L.next p .bend).balanced := mt (L.balance_bend p).mp hl
      have hf : o=false := Bool.eq_false_iff.mpr (mt ho hn)
      simp only [hf,logs,drops,logBase,Bool.false_eq_true,↓reduceIte,hn,and_false,add_zero]
      change _ ≤ (L.level p).up+0
      omega
    | add i =>
      by_cases ht : (L.next p (.add i)).balanced
      · have hh := (L.balance_add p i).mp ht
        have he : (L.next p (.add i)).up=(L.level p).up+1 := by simp only [next,gain,ite_eq_left hh]; rfl
        rw [he]
        cases o <;> simp [logs,logBase,drops,ht] <;> omega
      have hf : o=false := Bool.eq_false_iff.mpr (mt ho ht)
      have hh := mt (L.balance_add p i).mpr ht
      have he : (L.next p (.add i)).up=(L.level p).up := by simp only [next,gain,ite_eq_right hh]; simp only [Charge.plus,L.noUp,add_zero]
      rw [he]; simp [logs,logBase,drops,ht,hf]; omega
    | lower =>
      have he : (L.next p .lower).up=(L.level p).up := by unfold next gain; split_ifs <;> rfl
      obtain ⟨hv,hd⟩ := hl
      rw [he]
      by_cases ht : (L.next p .lower).balanced
      · have hh : L.credit p=1 := ite_eq_left ⟨hv,(L.balance_lower p).mp ht⟩
        rw [hh] at ih
        cases o <;> simp [logs,logBase,drops,ht] <;> omega
      have hf : o=false := Bool.eq_false_iff.mpr (mt ho ht)
      simp [logs,logBase,drops,ht,hf]; omega

lemma finite_budget (hp : L.Good p) (k : ℕ) (hk : (L.level p).common ≤ k) :
    (L.level p).up ≤ k ∧ (L.level p).down ≤ k ∧ logs p ≤ k ∧ drops p ≤ k := by
  have hv := L.bounds p
  have ht := L.credits p hp
  omega

end Law
end Hilbert16.Transfer.Sector.Annulus

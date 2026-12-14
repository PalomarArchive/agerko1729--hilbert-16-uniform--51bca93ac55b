module

public import Hilbert16.Transfer.Residue.Extend

@[expose] public section

/-! Near a vertical approach to zero the number of inverse powers
of the slope needed for a residue depends only on its first charge. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
namespace Grid
variable {A T : ℝ} (R : Grid)

def vertical (c : ℂ) := ‖c‖ / 2 ≤ |c.im|
def sector (c : ℂ) (l : List Charge) (u : Charge) :=
  ∀ a ∈ l, u ∈ l → |a.1-u.1|/2 ≤ ‖value a c-value u c‖

lemma vertical.sector (h : vertical c) (hc : c ≠ 0) (l u) : sector c l u := by
  intro a _ _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hc)
  calc
    _ = |a.1-u.1| * (‖c‖/2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (across a u c)

lemma narrow {X : ℝ} (hl : ∀ a ∈ l, a ∈ R.S) (hb : ∀ a ∈ l, |a.2| ≤ X)
    (he : 4*X*‖c‖ ≤ R.ω) (u) : sector c l u := by
  intro a ha hu
  by_cases h : a.1=u.1
  · simp [h]
  have hr := (R.distance (hl a ha) (hl u hu) (by rintro rfl; exact h rfl)).resolve_right (fun hh => h hh.1)
  have ht : |a.2-u.2| ≤ 2*X := by linarith [abs_sub a.2 u.2,hb a ha,hb u hu]
  have hv := norm_sub_le (value a c-value u c) (((a.2-u.2:ℝ):ℂ)*c)
  have hw : value a c-value u c-((a.2-u.2:ℝ):ℂ)*c = (a.1-u.1:ℝ) := by
    simp only [value,Complex.ofReal_sub]; ring
  rw [hw,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hv
  linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg c)]

def factor (n : ℕ) := max 1 (4*n/R.ω)

def regularCost (hA : 0 < A) (n : ℕ) (c : ℂ) : Cost A where
  N := max 1 n
  bonus := max 1 (4*n/(R.ω*‖c‖))
  pos := hA
  count := by omega
  large := le_max_left _ _

lemma regularCost_bound (hA : 0 < A) (hc : c ≠ 0) (h : ‖c‖ ≤ 1) (n : ℕ) :
    ‖c‖^n * (R.regularCost hA n c).constant ≤ R.factor n ^ n := by
  cases n with
  | zero => simp [Cost.constant,regularCost]
  | succ n =>
    have hnc := norm_pos_iff.mpr hc
    change _ * _ ^ max 1 (n+1) ≤ _
    rw [max_eq_right (by omega),← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg hnc.le (zero_le_one.trans (R.regularCost hA (n+1) c).large))
    unfold regularCost factor
    dsimp only
    rw [mul_max_of_nonneg _ _ hnc.le,mul_one]
    apply max_le_max h
    have hw := R.pos
    exact le_of_eq (by field_simp)

lemma guardAngle {L : Letters I} (hA : 0 < A)
    (hs : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I)
    (hc : c ≠ 0) (hno : ‖c‖ ≤ 1) (hv : sector c (L.costs w) u) (he : u.1 ≤ A*n) :
    (R.regularCost hA n c).Enough u c (L.costs w) := by
  let G := R.regularCost hA n c
  have hG : n ≤ G.N := le_max_right _ _
  have hc' := norm_pos_iff.mpr hc
  have ht := mul_pos R.pos hc'
  change G.Enough u c _
  intro l hl hu hm
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu)
  by_cases h : v.length ≤ n
  · obtain ⟨b,hb,hb'⟩ := hm
    obtain ⟨k,hk⟩ := separate hu hb hb'
    have hi : v.length=k.length+1 := by simpa using hk.length_eq
    have hv' := hv b (hl.subset hb) (hl.subset hu)
    have hg : R.ω*‖c‖/2 ≤ ‖value b c-value u c‖ := by
      rcases R.distance (hs.costs w b (hl.subset hb)) (hs.costs w u (hl.subset hu)) hb' with hh|⟨hh,hh'⟩
      · linarith [mul_le_of_le_one_right R.pos.le hno]
      rw [← value_sub,value,Prod.fst_sub,Prod.snd_sub,hh,sub_self,Complex.ofReal_zero,zero_add,
        norm_mul,Complex.norm_real,Real.norm_eq_abs]
      linarith [mul_le_mul_of_nonneg_right hh' hc'.le]
    refine ⟨⟨b,k,hk,?_⟩⟩
    have hu' : (k.length:ℝ)+1 ≤ n := by rw [hi] at h; exact_mod_cast h
    rw [Cost.price,ite_eq_left (by omega)]
    calc
      _ ≤ 2*(n:ℝ) := by linarith
      _ = (R.ω*‖c‖/2)*(4*n/(R.ω*‖c‖)) := by have := R.pos; field_simp; ring
      _ ≤ _ := mul_le_mul hg ((le_max_right _ _).trans (le_mul_of_one_le_left
        (zero_le_one.trans G.large) (margin_ge A))) (by positivity) (norm_nonneg _)
  obtain ⟨b,hb,hb'⟩ := hp.spread w a v hl
  change 2*A*v.length ≤ (value b 0).re at hb'
  simp only [value,mul_zero,add_zero,Complex.ofReal_re] at hb'
  have hi : (n:ℝ) < v.length := by exact_mod_cast (Nat.lt_of_not_ge h)
  have hq : A*v.length < b.1-u.1 := by linarith only [he,hb',mul_lt_mul_of_pos_left hi hA]
  have hv' : 0 ≤ A*v.length := by positivity
  obtain ⟨k,hk⟩ := separate hu hb (show b ≠ u by rintro rfl; linarith)
  have hlen : v.length=k.length+1 := by simpa using hk.length_eq
  refine ⟨⟨b,k,hk,?_⟩⟩
  have hg := hv b (hl.subset hb) (hl.subset hu)
  rw [abs_of_pos (hv'.trans_lt hq)] at hg
  have hp' : 4/A ≤ G.price k.length := by
    refine (le_max_right 1 _).trans (le_mul_of_one_le_right (margin_pos A).le ?_)
    split_ifs
    · exact G.large
    exact le_rfl
  calc
    _ = A*v.length/2 * (4/A) := by rw [hlen,Nat.cast_add,Nat.cast_one]; field_simp; ring
    _ ≤ _ := mul_le_mul (by linarith) hp' (by positivity) (norm_nonneg _)

end Grid
end Residue
end Hilbert16.Transfer.Cluster


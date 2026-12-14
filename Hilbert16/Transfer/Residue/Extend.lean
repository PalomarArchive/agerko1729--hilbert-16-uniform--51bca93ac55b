module

public import Hilbert16.Transfer.Residue.Limit

@[expose] public section

/-! For large opposite charges only the number of expensive
deletions grows with the charge. The loss per deletion depends
on the principal charge and the angle, not the opposite charge. -/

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

def costMore (hA : 0 < A) (n m : ℕ) (δ : ℝ) : Cost A where
  N := n+m+1
  bonus := max (δ⁻¹) (R.cost hA n δ).bonus
  pos := hA
  count := Nat.succ_pos _
  large := (R.cost hA n δ).large.trans (le_max_right _ _)

variable {R} {L : Letters I} {δ : ℝ} {m : ℕ}

lemma Good.guard (hc : R.Good c) (hA : 0 < A) (hd : 0 < δ) (hv : δ ≤ |c.im|)
    (hs : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I)
    (hu : u ∈ R.S) (he : u.1 ≤ A*(n+1)) (hh : ‖value u c‖ ≤ A*((n:ℝ)+m+1)/2) :
    (R.costMore hA n m δ).Enough u c (L.costs w) := by
  let G := R.costMore hA n m δ
  have hG : G.N=n+m+1 := rfl
  have hbpos := zero_lt_one.trans_le G.large
  have he₁ : (R.cost hA n δ).bonus ≤ G.bonus := le_max_right _ _
  have he₂ : δ⁻¹ ≤ G.bonus := le_max_left _ _
  change G.Enough u c _
  intro l hl hu' hm
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu')
  by_cases h : v.length ≤ n+1
  · obtain ⟨b,hb,hb'⟩ := hm
    obtain ⟨k,hk⟩ := separate hu' hb hb'
    have hi : v.length=k.length+1 := by simpa using hk.length_eq
    refine ⟨⟨b,k,hk,?_⟩⟩
    rw [Cost.price,ite_eq_left (by omega),← mul_assoc]
    have ha := R.distance_cost hA n hd hc hv (hs.costs w b (hl.subset hb)) hu hb'
    have ht : (k.length:ℝ)+1 ≤ (R.cost hA n δ).N := by
      change _ ≤ ((n+1:ℕ):ℝ)
      rw [hi] at h
      exact_mod_cast h
    exact ((mul_le_mul_of_nonneg_left ht (by norm_num)).trans ha).trans
      (mul_le_mul_of_nonneg_left he₁ (mul_nonneg (norm_nonneg _) (margin_pos _).le))
  obtain ⟨b,hb,hb'⟩ := hp.spread w a v hl
  change 2*A*v.length ≤ (value b 0).re at hb'
  simp only [value,mul_zero,add_zero,Complex.ofReal_re] at hb'
  have hi : (n:ℝ)+1 < v.length := by exact_mod_cast (Nat.lt_of_not_ge h)
  have hq : A*v.length < b.1-u.1 := by linarith only [he,hb',mul_lt_mul_of_pos_left hi hA]
  have hv' : 0 ≤ A*v.length := by positivity
  obtain ⟨k,hk⟩ := separate hu' hb (show b ≠ u by rintro rfl; linarith)
  have hlen : v.length=k.length+1 := by simpa using hk.length_eq
  refine ⟨⟨b,k,hk,?_⟩⟩
  let X := ‖value b c-value u c‖
  have hx : 0 ≤ X := norm_nonneg _
  have hg : A*v.length/2 ≤ X*(if k.length < G.N then G.bonus else 1) := by
    split_ifs with hg
    · have ht := across b u c
      rw [abs_of_pos (hv'.trans_lt hq)] at ht
      have h' : (A*v.length)*δ ≤ X := ((mul_le_mul hq.le hv hd.le (hv'.trans_lt hq).le).trans ht).trans
        (mul_le_of_le_one_right hx hc.one)
      have hv'' : A*v.length ≤ X*δ⁻¹ := (le_div_iff₀ hd).mpr h'
      linarith [mul_le_mul_of_nonneg_left he₂ hx]
    rw [mul_one]
    have ht : (n:ℝ)+m+1 ≤ v.length := by exact_mod_cast (show n+m+1 ≤ v.length by omega)
    have hs' := (hc.shape (hs.costs w _ (hl.subset hb))).1
    unfold X
    linarith [norm_sub_norm_le (value b c) (value u c),mul_le_mul_of_nonneg_left ht hA.le]
  have ht := mul_le_mul hg (le_max_right 1 (4/A)) (by positivity) ((by positivity : 0 ≤ A*v.length/2).trans hg)
  calc
    _ = A*v.length/2 * (4/A) := by rw [hlen,Nat.cast_add,Nat.cast_one]; field_simp; ring
    _ ≤ _ := ht.trans_eq (by unfold Cost.price X margin; ring)

end Grid
end Residue
end Hilbert16.Transfer.Cluster


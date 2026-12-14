module

public import Hilbert16.Transfer.Residue.Reserve

@[expose] public section

/-! At zero fast charge no initial pole loss is needed.
Pay only for deletions up to the slow charge of the pole. -/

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

def limited (hA : 0 < A) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) : Cost A :=
  if hm : m=0 then free hA else ⟨m,B,hA,Nat.pos_of_ne_zero hm,hB⟩

lemma limited_value (hA : 0 < A) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    (limited hA m B hB).constant = B^m := by
  unfold limited
  split
  next h => simp [h]
  rfl

lemma limited_price (hA : 0 < A) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) (k : ℕ) :
    (limited hA m B hB).price k = margin A * (if k < m then B else 1) := by
  unfold limited
  split
  next h => simp [h,Cost.price,free]
  rfl

variable {R} {L : Letters I} {δ B : ℝ} {m : ℕ}

lemma Good.guard_zero (hc : R.Good c) (hA : 0 < A) (hd : 0 < δ) (hv : δ ≤ |c.im|)
    (hs : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I)
    (hu : u.1 = 0) (hh : ‖value u c‖ ≤ A*((m:ℝ)+1)/2) (hB : 1 ≤ B) (he : δ⁻¹ ≤ B) :
    (limited hA m B hB).Enough u c (L.costs w) := by
  intro l hl hu' hm
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu')
  have hlen : 0 < v.length := by
    obtain ⟨b,hb,hb'⟩ := hm
    obtain ⟨k,hk⟩ := separate hu' hb hb'
    have hi : v.length=k.length+1 := by simpa using hk.length_eq
    omega
  obtain ⟨b,hb,hb'⟩ := hp.spread w a v hl
  change 2*A*v.length ≤ (value b 0).re at hb'
  simp only [value,mul_zero,add_zero,Complex.ofReal_re] at hb'
  have hq : 0 < A*v.length := by positivity
  have ht : A*v.length < b.1-u.1 := by linarith
  obtain ⟨k,hk⟩ := separate hu' hb (show b ≠ u by rintro rfl; linarith)
  have hlen : v.length=k.length+1 := by simpa using hk.length_eq
  refine ⟨⟨b,k,hk,?_⟩⟩
  let X := ‖value b c-value u c‖
  have hx : 0 ≤ X := norm_nonneg _
  have hg : A*v.length/2 ≤ X*(if k.length < m then B else 1) := by
    split_ifs with hj
    · have ha := across b u c
      rw [abs_of_pos (hq.trans ht)] at ha
      have h' : (A*v.length)*δ ≤ X := ((mul_le_mul ht.le hv hd.le (hq.trans ht).le).trans ha).trans
        (mul_le_of_le_one_right hx hc.one)
      have hv' : A*v.length ≤ X*δ⁻¹ := (le_div_iff₀ hd).mpr h'
      linarith [mul_le_mul_of_nonneg_left he hx]
    rw [mul_one]
    have hi : (m:ℝ)+1 ≤ v.length := by exact_mod_cast (show m+1 ≤ v.length by omega)
    have hs' := (hc.shape (hs.costs w _ (hl.subset hb))).1
    unfold X
    linarith [norm_sub_norm_le (value b c) (value u c),mul_le_mul_of_nonneg_left hi hA.le]
  have hj := mul_le_mul hg (le_max_right 1 (4/A)) (by positivity) ((by positivity : 0 ≤ A*v.length/2).trans hg)
  calc
    _ = A*v.length/2 * (4/A) := by rw [hlen,Nat.cast_add,Nat.cast_one]; field_simp; ring
    _ ≤ _ := hj.trans_eq (by rw [limited_price]; unfold X margin; ring)

end Grid
end Residue
end Hilbert16.Transfer.Cluster

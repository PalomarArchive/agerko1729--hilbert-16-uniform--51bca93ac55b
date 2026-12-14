module

public import Hilbert16.Transfer.Rapid.Stride

@[expose] public section

/-! Lattice separation for a large complex damping rate. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}

lemma re_distance (a b : Charge) : |a.1-b.1+(a.2-b.2)*c.re| ≤ distance c a b := by
  have h := Complex.abs_re_le_norm (value a c - value b c)
  refine le_trans ?_ h
  simp only [Complex.sub_re,value,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [sub_mul]; exact le_of_eq (by congr 1; ring)

lemma im_distance (a b : Charge) : |a.2-b.2| * |c.im| ≤ distance c a b := by
  rw [← abs_mul]
  simpa [distance,value,Complex.mul_im,sub_mul] using Complex.abs_im_le_norm (value a c-value b c)

def Escape (c : ℂ) := 4 ≤ c.re ∨ 4 ≤ |c.im|

lemma Escape.far (h : Escape c) (hω : 0 < ω) (l : List Charge) (i j : ℕ) : Far ω c l i j := by
  intro s _ hs ha
  by_contra! hn
  have hz : ω*(j:ℝ) ≤ ω*s.slow := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hω.le
  have hw : 2*(i:ℝ)+2 ≤ s.degree := by exact_mod_cast hs
  let a := s.charge ω
  let b := label ω i j
  have hv : 0 ≤ a.2-b.2 := by change 0 ≤ (s.degree:ℝ)-i; linarith [Nat.cast_nonneg (α := ℝ) i]
  have ht : (a.2-b.2)*4 ≤ distance c a b := by
    rcases h with h|h
    · have he := (le_abs_self _).trans (re_distance (c := c) a b)
      change b.1 ≤ a.1 at hz
      linarith only [he,mul_le_mul_of_nonneg_left h hv,hz]
    have he := im_distance (c := c) a b
    rw [abs_of_nonneg hv] at he
    exact (mul_le_mul_of_nonneg_left h hv).trans he
  change ((s.degree:ℝ)-i)*4 ≤ _ at ht
  have hm : mass a ≤ (s.degree:ℝ)+1 := mass_bound
  have hn : mass b ≤ (i:ℝ)+1 := mass_bound
  change distance c a b ≤ mass a+mass b at ha
  linarith only [ht,hm,hn,ha,hw,Nat.cast_nonneg (α := ℝ) i]

def Separate (ω δ : ℝ) (c : ℂ) (l : List Charge) := ∀ i j m n,
  label ω i j ∈ l → label ω m n ∈ l → δ*|(i:ℝ)-m| ≤ distance c (label ω i j) (label ω m n)

lemma separate_im {δ : ℝ} (hd : δ ≤ |c.im|) (ω l) : Separate ω δ c l := by
  intro i j m n _ _
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans (im_distance (label ω i j) (label ω m n))

lemma apart_nat (h : i ≠ j) : 1 ≤ |(i:ℝ)-j| := by
  rcases lt_or_gt_of_ne h with h|h
  · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [neg_le_abs ((i:ℝ)-j)]
  have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast h
  linarith [le_abs_self ((i:ℝ)-j)]

lemma apart_layer (hp : 0 < ω) (h : j ≠ n) : ω ≤ distance c (label ω i j) (label ω i n) := by
  have he := re_distance (c := c) (label ω i j) (label ω i n)
  change |ω*j-ω*n+((i:ℝ)-i)*c.re| ≤ _ at he
  rw [sub_self,zero_mul,add_zero,← mul_sub,abs_mul,abs_of_pos hp] at he
  exact (le_mul_of_one_le_right hp.le (apart_nat h)).trans he

end Rapid
end Hilbert16.Transfer.Cluster

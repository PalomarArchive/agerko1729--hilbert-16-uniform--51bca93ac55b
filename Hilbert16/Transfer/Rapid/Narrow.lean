module

public import Hilbert16.Transfer.Rapid.Extract
public import Hilbert16.Transfer.Residue.Filling

@[expose] public section

/-! The reciprocal slope extends through zero for each
word, on a disc inversely proportional to its width. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {F : Family L J} {y : Y} {C d A T : ℝ} {w : List I}
namespace Scheme
variable (P : Scheme F ω)
include P

def disc (_P : Scheme F ω) (w : List I) := 1/(8*width L w)

lemma disc_pos : 0 < P.disc w := by have := (P.extent w).1; unfold disc; positivity

lemma separate (hc : 8*width L w ≤ ‖c‖) : Separate ω 4 c (L.costs w) := by
  intro i j m n hi hm
  by_cases he : i=m
  · rw [he,sub_self,abs_zero,mul_zero]; exact norm_nonneg _
  let a := label ω i j
  let b := label ω m n
  let X := width L w
  have hx := (P.extent w).1
  have hs : |a.1-b.1| ≤ X := by
    rw [abs_le]
    have ha := (P.toLayers.positive _ hi).1
    have hb := (P.toLayers.positive _ hm).1
    unfold a b X
    constructor <;> linarith [(P.extent w).2 _ hi,(P.extent w).2 _ hm]
  have ht := norm_sub_le (value a c-value b c) (↑(a.1-b.1):ℂ)
  have hv : value a c-value b c - (a.1-b.1:ℝ) = ((a.2-b.2:ℝ):ℂ)*c := by
    simp only [value,Complex.ofReal_sub]; ring
  rw [hv,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at ht
  let D := |(i:ℝ)-m|
  have hd : 1 ≤ D := apart_nat he
  change D*‖c‖ ≤ distance c a b + |a.1-b.1| at ht
  change 4*D ≤ distance c a b
  change 1 ≤ X at hx
  change 8*X ≤ ‖c‖ at hc
  nlinarith only [ht,hs,hx,hd,hc]

lemma clear_guard (h : Separate ω 4 c (L.costs w)) (i j : ℕ) :
    Guard (base ω i/1) (span ω i j) c (label ω i j) (L.costs w) := by
  by_cases hh : label ω i j ∈ L.costs w
  swap
  · exact ⟨base_one P.pos one_pos le_rfl i,fun _ hk hu _ => (hh (hk.subset hu)).elim⟩
  have hv : Separate ω 1 c (L.costs w) := fun _ _ _ _ ha hb =>
    (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)).trans (h _ _ _ _ ha hb)
  refine P.toLayers.rect hv one_pos le_rfl ?_ le_rfl le_rfl
  intro s hs hd hg
  have hx : 2*(i:ℝ)+2 ≤ s.degree := by exact_mod_cast hd
  have hi := h s.degree s.slow i j hs hh
  change 4*|(s.degree:ℝ)-i| ≤ distance c (s.charge ω) (label ω i j) at hi
  have hm : mass (s.charge ω) ≤ (s.degree:ℝ)+1 := mass_bound
  have hu := mass_bound (ω := ω) (i := i) (j := j)
  linarith only [hg,hx,hi,hm,hu,le_abs_self ((s.degree:ℝ)-i),Nat.cast_nonneg (α := ℝ) i]

def atom (_P : Scheme F ω) (i j m : ℕ) (w : List I) (c : ℂ) := part (label ω i j) m c⁻¹ (L.costs w) / m.factorial
def filled (i j m : ℕ) (w : List I) := Slow.Taylor.fill (P.atom i j m w)
def upper (i j : ℕ) (w : List I) := rate ω 1 i^(j+1)*P.weight w

lemma atom_bound (hc : c ≠ 0) (h : Separate ω 4 c⁻¹ (L.costs w)) (i j m : ℕ) :
    AnalyticAt ℂ (P.atom i j m w) c ∧ ‖P.atom i j m w c‖ ≤ P.upper i j w := by
  have hg := P.clear_guard h i j
  have ha := (hg.project P.toLayers (.refl _) m).1
  refine ⟨(ha.comp_of_eq (analyticAt_id.inv hc) rfl).div_const,?_⟩
  rw [atom,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact (P.raw_bound hg m).trans_eq (by unfold upper rate span; rw [pow_mul]; ring)

lemma filled_disc (i j m : ℕ) (w : List I) : Slow.Taylor.Disc (P.filled i j m w) (P.disc w) (P.upper i j w) := by
  refine Slow.Taylor.disc_fill P.disc_pos fun c hc hv => P.atom_bound hc (P.separate ?_) i j m
  have hw := (P.extent w).1
  rw [norm_inv,le_inv_comm₀ (by positivity) (norm_pos_iff.mpr hc)]
  simpa [disc] using hv

lemma filled_vertical (hc : 4 ≤ |(c⁻¹).im|) (i j m : ℕ) (w : List I) :
    ‖P.filled i j m w c‖ ≤ P.upper i j w := by
  have ha : c ≠ 0 := by rintro rfl; norm_num at hc
  rw [filled,Slow.Taylor.fill_eq ha]
  exact (P.atom_bound ha (separate_im hc _ _) i j m).2

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster

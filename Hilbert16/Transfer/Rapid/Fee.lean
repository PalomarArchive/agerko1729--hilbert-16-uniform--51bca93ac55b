module

public import Hilbert16.Transfer.Rapid.Pole

@[expose] public section

/-! Uniform cost for a rectangle of lattice labels. -/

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

def span (ω : ℝ) (i j : ℕ) := steps ω i 1 * (j+1)
def rate (ω δ : ℝ) (i : ℕ) := (base ω i/δ)^steps ω i 1

lemma steps_le (hω : 0 < ω) (hi : m ≤ i) (hj : n ≤ j) : steps ω m n ≤ span ω i j := by
  calc
    _ ≤ steps ω i j := by unfold steps; gcongr
    _ ≤ _ := by
      unfold steps span
      rw [steps,mul_assoc,mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
      generalize ⌈8*((i:ℝ)+1)/ω⌉₊ = e
      nlinarith

lemma base_one (hω : 0 < ω) (hd : 0 < δ) (he : δ ≤ 1) (i : ℕ) : 1 ≤ base ω i/δ :=
  (le_div_iff₀ hd).mpr (by linarith [base_lower (i := i) hω,Nat.cast_nonneg (α := ℝ) i])

lemma rate_one (hω : 0 < ω) (hd : 0 < δ) (he : δ ≤ 1) (i : ℕ) : 1 ≤ rate ω δ i :=
  one_le_pow₀ (base_one hω hd he i)

lemma Layers.rect (R : Layers L ω) (hs : Separate ω δ c (L.costs w)) (hd : 0 < δ) (he : δ ≤ 1)
    (hf : Far ω c (L.costs w) m n) (hi : m ≤ i) (hj : n ≤ j) :
    Guard (base ω i/δ) (span ω i j) c (label ω m n) (L.costs w) := by
  refine R.guard hs hd he hf ?_ (steps_le R.pos hi hj)
  have hp := R.pos; unfold base; gcongr

structure Region (δ : ℝ) (c : ℂ) : Prop where
  pos : 0 < δ
  short : δ ≤ 1
  across : δ < |c.im|
  strong : 4 < c.re ∨ 4 < |c.im|

lemma Region.open (h : Region δ c) : ∀ᶠ u in 𝓝 c, Region δ u := by
  have hh : ContinuousAt (fun c : ℂ => |c.im|) c := by fun_prop
  have he : ∀ᶠ u in 𝓝 c, 4 < u.re ∨ 4 < |u.im| := by
    rcases h.strong with h|h
    · exact (Complex.continuous_re.continuousAt.tendsto.eventually_const_lt h).mono fun _ => Or.inl
    exact (hh.tendsto.eventually_const_lt h).mono fun _ => Or.inr
  filter_upwards [hh.tendsto.eventually_const_lt h.across,he] with x ha hb
  exact ⟨h.pos,h.short,ha,hb⟩

lemma Region.guards (h : Region δ c) (R : Layers L ω) (hi : m ≤ i) (hj : n ≤ j) (w : List I) :
    Guard (base ω i/δ) (span ω i j) c (label ω m n) (L.costs w) :=
  R.rect (separate_im h.across.le _ _) h.pos h.short (Escape.far (h.strong.imp LT.lt.le LT.lt.le) R.pos _ _ _) hi hj

namespace Scheme
variable (P : Scheme F ω)
include P

def piece (_P : Scheme F ω) (i j m : ℕ) (x : ℂ × Y) := F.pole (label ω i j,m) (x.1⁻¹,x.2) / m.factorial

variable (h : Region δ c⁻¹) (hy : y ∈ J)
include h hy

lemma piece_hol (i j m : ℕ) : AnalyticAt ℂ (P.piece i j m) (c,y) := by
  have hz : c ≠ 0 := by rintro rfl; simpa using (h.pos.trans h.across)
  have ha := P.pole_hol (s := (label ω i j,m)) hy (h.open.mono fun _ hu => hu.guards P.toLayers le_rfl le_rfl)
  exact (ha.comp_of_eq ((analyticAt_fst.inv hz).prod analyticAt_snd) rfl).div_const

lemma piece_bound (hi : n ≤ i) (j m : ℕ) :
    ‖P.piece n j m (c,y)‖ ≤ rate ω δ i^(j+1)*(∑' w,F.B.weightOf w) := by
  let s := (label ω n j,m)
  have ht := h.guards P.toLayers hi (le_refl j)
  have hh := (P.pole_sum (s := s) hy ht).norm_le_of_bounded (F.B.summable.hasSum.mul_left _)
    (fun w => (P.pole_term (s := s) hy (ht w)).2)
  rw [piece,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact hh.trans_eq (by simp only [s,span,rate,pow_mul]; ring)

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster

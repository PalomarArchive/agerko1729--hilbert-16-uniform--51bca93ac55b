module

public import Hilbert16.Transfer.Rapid.Load

@[expose] public section

/-! The loss for a pair is only charged while the word
has length bounded in terms of the target layer charge. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}

variable {δ B : ℝ} {N : ℕ} {u : Charge}

def base (ω : ℝ) (i : ℕ) := (2*(i:ℝ)+3) / min 1 ω
lemma base_lower (hω : 0 < ω) : 2*(i:ℝ)+3 ≤ base ω i := by
  rw [base,le_div_iff₀ (lt_min one_pos hω)]
  exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

lemma Separate.price (hs : Separate ω δ c l) (hd : 0 < δ) (he : δ ≤ 1) (hω : 0 < ω)
    (ha : label ω i j ∈ l) (hb : label ω m n ∈ l) (hn : label ω m n ≠ label ω i j) :
    mass (label ω m n)+mass (label ω i j) ≤ distance c (label ω m n) (label ω i j)*(base ω i/δ) := by
  let X := distance c (label ω m n) (label ω i j)
  have hx : 0 ≤ X := norm_nonneg _
  have hi := mass_bound (ω := ω) (i := i) (j := j)
  have hm := mass_bound (ω := ω) (i := m) (j := n)
  have ht := Nat.cast_nonneg (α := ℝ) i
  have hu := base_lower (i := i) hω
  have hv : 0 ≤ base ω i := by linarith
  change _ ≤ X*(base ω i/δ)
  by_cases h : m=i
  · subst m
    have hy : ω ≤ X := apart_layer hω (fun h => hn (h ▸ rfl))
    have hj : 2*(i:ℝ)+3 ≤ X * base ω i := by
      rw [base,← mul_div_assoc,le_div_iff₀ (lt_min one_pos hω),mul_comm X]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hy) (by positivity)
    exact (by linarith : _ ≤ X*base ω i).trans
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mpr (mul_le_of_le_one_right hv he)) hx)
  have hj := apart_nat h
  have hb' : |(m:ℝ)-i| ≤ X/δ := (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact hs _ _ _ _ hb ha)
  have hh := mul_le_mul hb' hu (by positivity) (div_nonneg hx hd.le)
  have hk := mul_le_mul_of_nonneg_right hj (show 0 ≤ 2*(i:ℝ)+2 by positivity)
  rw [div_mul_eq_mul_div,mul_div_assoc] at hh
  linarith only [hi,hm,hh,hk,le_abs_self ((m:ℝ)-i)]

structure Guard (B : ℝ) (N : ℕ) (c : ℂ) (u : Charge) (l : List Charge) : Prop where
  high : 1 ≤ B
  budget : ∀ k : List Charge, k.Subperm l → u ∈ k → (∃ b ∈ k, b ≠ u) →
    ∃ b ∈ k, mass b+mass u ≤ distance c b u * (if k.length ≤ N then B else 1)

lemma Guard.mono (h : Guard B N c u l) (hk : k.Subperm l) : Guard B N c u k :=
  ⟨h.high,fun _ hs => h.budget _ (hs.trans hk)⟩

lemma Layers.guard (R : Layers L ω) {w : List I} (hs : Separate ω δ c (L.costs w)) (hd : 0 < δ) (he : δ ≤ 1)
    (hf : Far ω c (L.costs w) i j) (hB : base ω i/δ ≤ B) (hn : steps ω i j ≤ N) :
    Guard B N c (label ω i j) (L.costs w) := by
  have hb : 1 ≤ B := ((le_div_iff₀ hd).mpr (by linarith [base_lower (i := i) R.pos,Nat.cast_nonneg (α := ℝ) i])).trans hB
  refine ⟨hb,fun k hk hu ⟨b,hk',hv⟩ => ?_⟩
  split_ifs with ha
  · obtain ⟨s,rfl,_⟩ := R.mem (hk.subset hk')
    refine ⟨_,hk',(hs.price hd he R.pos (hk.subset hu) (hk.subset hk') hv).trans ?_⟩
    exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)
  by_contra! h
  exact ha ((R.short hk hu (fun s hs => hf s (hk.subset hs))
    (fun v hv => by simpa only [mul_one] using (h v hv).le)).trans hn)

end Rapid
end Hilbert16.Transfer.Cluster

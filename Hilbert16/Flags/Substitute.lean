module

public import Hilbert16.Flags.Spectrum

@[expose] public section

/-!
# Formal substitution and dependence on earlier coefficients

At a regular solve the unperturbed linear term is moved to
the left side of the equation. Every remaining linear
coefficient has zero constant term. The coefficient rule then
depends strictly on earlier coefficients of the unknowns.
-/

noncomputable section
open Set
namespace Hilbert16.Flags.Spectrum
variable {n : ℕ} {I R : Type*} [CommRing R] (S : Spectrum n)
variable {X Y : I → Series n R} {b : Series n R}

def term (b : Series n R) (X : I → Series n R) : List I → Series n R
  | [] => b
  | i :: w => X i * term b X w

theorem term_eq (b : Series n R) (X : I → Series n R) (w : List I) :
    term b X w = b * (w.map X).prod := by
  induction w with
  | nil => simp [term]
  | cons i w ih => simp [term,ih,mul_left_comm]

theorem term_on (hb : S.On b) (hx : ∀ i, S.Increment (X i)) (w : List I) :
    S.On (term b X w) := by
  induction w with
  | nil => exact hb
  | cons i w ih => exact S.on_mul (hx i).1 ih

theorem term_positive (hb : S.On b) (hx : ∀ i, S.Increment (X i)) {w : List I}
    (h : w ≠ [] ∨ b.coeff 0 = 0) : S.Increment (term b X w) := by
  cases w with
  | nil => exact S.increment_of_zero hb (h.resolve_left (not_not.mpr rfl))
  | cons i w => exact S.mul_increment (hx i) (S.term_on hb hx w)

theorem term_permits (hb : S.On b) (hx : ∀ i, S.Increment (X i)) (w : List I)
    {a : Exponent n} (h : (term b X w).coeff a ≠ 0) : S.permits w a := by
  induction w generalizing a with
  | nil => exact hb h
  | cons i w ih =>
    have ht := S.term_on hb hx w
    obtain ⟨p,hp,q,hq,he⟩ := HahnSeries.support_mul_subset
      (x := (X i).val) (y := (term b X w).val) h
    exact ⟨(p,q),S.mem_splits.mpr ⟨(hx i).1 hp,ht hq,he⟩,(hx i).2.pos hp,ih hq⟩

theorem term_congr (hb : S.On b) (hx : ∀ i, S.Increment (X i))
    (hy : ∀ i, S.Increment (Y i)) (w : List I) {a : Exponent n}
    (he : ∀ i p, p ≤ a → (X i).coeff p = (Y i).coeff p) :
    (term b X w).coeff a = (term b Y w).coeff a := by
  induction w generalizing a with
  | nil => rfl
  | cons i w ih =>
    rw [term,term,S.coeff_mul (hx i).1 (S.term_on hb hx w),
      S.coeff_mul (hy i).1 (S.term_on hb hy w)]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h₁,h₂,hh⟩ := S.mem_splits.mp hp
    have h₁' : p.1 ≤ a := hh ▸ le_add_of_nonneg_right (S.nonneg h₂)
    have h₂' : p.2 ≤ a := hh ▸ le_add_of_nonneg_left (S.nonneg h₁)
    rw [he _ _ h₁',ih (fun j q hq => he j q (hq.trans h₂'))]

theorem term_strict (hb : S.On b) (hx : ∀ i, S.Increment (X i))
    (hy : ∀ i, S.Increment (Y i)) (w : List I) (hw : ∀ i, w = [i] → b.coeff 0 = 0)
    {a : Exponent n} (he : ∀ i p, p < a → (X i).coeff p = (Y i).coeff p) :
    (term b X w).coeff a = (term b Y w).coeff a := by
  cases w with
  | nil => rfl
  | cons i w =>
    have ht : w ≠ [] ∨ b.coeff 0 = 0 := by
      by_cases h : w = []
      · exact .inr (hw i (by rw [h]))
      · exact .inl h
    have h₁ := S.term_positive hb hx ht
    have h₂ := S.term_positive hb hy ht
    rw [term,term,S.coeff_mul (hx i).1 h₁.1,S.coeff_mul (hy i).1 h₂.1]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hh := (S.mem_splits.mp hp).2.2
    rcases le_or_gt p.1 0 with hz | hpos
    · rw [(hx i).2 _ hz,(hy i).2 _ hz,zero_mul,zero_mul]
    rcases le_or_gt p.2 0 with hz | hpos'
    · rw [h₁.2 _ hz,h₂.2 _ hz,mul_zero,mul_zero]
    have h₁' : p.1 < a := hh ▸ lt_add_of_pos_right _ hpos'
    have h₂' : p.2 < a := hh ▸ lt_add_of_pos_left _ hpos
    rw [he _ _ h₁',S.term_congr hb hx hy w (fun j q hq => he j q (hq.trans_lt h₂'))]

variable [Finite I]

def evaluate (B : List I → Series n R) (X : I → Series n R) : Series n R :=
  Series.ofCoeff (fun a => ∑ w ∈ S.words I a, (term (B w) X w).coeff a)
    (S.tree.mono (by
      intro a ha
      by_contra h
      exact ha (Finset.sum_eq_zero fun w hw => (h (S.mem_of_permits (S.mem_words.mp hw))).elim)))

theorem coeff_evaluate (B : List I → Series n R) (X : I → Series n R) (a : Exponent n) :
    (S.evaluate B X).coeff a = ∑ w ∈ S.words I a, (term (B w) X w).coeff a := rfl

theorem evaluate_on (B : List I → Series n R) (X : I → Series n R) :
    S.On (S.evaluate B X) := by
  intro a ha
  by_contra h
  exact ha (Finset.sum_eq_zero fun w hw => (h (S.mem_of_permits (S.mem_words.mp hw))).elim)

variable {B : List I → Series n R}

theorem coeff_evaluate_of_subset (hb : ∀ w, S.On (B w)) (hx : ∀ i, S.Increment (X i))
    (a : Exponent n) (J : Finset (List I)) (h : S.words I a ⊆ J) :
    (S.evaluate B X).coeff a = (∑ w ∈ J, term (B w) X w).coeff a := by
  rw [coeff_evaluate,Series.coeff_sum]
  exact Finset.sum_subset h fun w _ hn => Classical.byContradiction fun he =>
    hn (S.mem_words.mpr (S.term_permits (hb w) hx w he))

theorem evaluate_independent (T : Spectrum n) (hb : ∀ w, S.On (B w))
    (hx : ∀ i, S.Increment (X i)) (hb' : ∀ w, T.On (B w))
    (hx' : ∀ i, T.Increment (X i)) : S.evaluate B X = T.evaluate B X := by
  classical
  apply Series.ext
  intro a
  let J := S.words I a ∪ T.words I a
  rw [S.coeff_evaluate_of_subset hb hx a J Finset.subset_union_left,
    T.coeff_evaluate_of_subset hb' hx' a J Finset.subset_union_right]

theorem coeff_evaluate_zero (hb : ∀ w, S.On (B w)) (hx : ∀ i, S.Increment (X i)) :
    (S.evaluate B X).coeff 0 = (B []).coeff 0 := by
  rw [coeff_evaluate]
  refine Finset.sum_eq_single [] (fun w _ h => ?_) (fun h => ?_)
  · exact (S.term_positive (hb w) hx (.inl h)).2 0 le_rfl
  · exact (h (S.mem_words.mpr S.M.zero_mem)).elim

theorem evaluate_increment (hb : ∀ w, S.On (B w)) (hx : ∀ i, S.Increment (X i))
    (h₀ : (B []).coeff 0 = 0) : S.Increment (S.evaluate B X) :=
  S.increment_of_zero (S.evaluate_on B X) ((S.coeff_evaluate_zero hb hx).trans h₀)

theorem evaluate_strict (hb : ∀ w, S.On (B w)) (hx : ∀ i, S.Increment (X i))
    (hy : ∀ i, S.Increment (Y i)) (h₁ : ∀ i, (B [i]).coeff 0 = 0)
    {a : Exponent n} (he : ∀ i p, p < a → (X i).coeff p = (Y i).coeff p) :
    (S.evaluate B X).coeff a = (S.evaluate B Y).coeff a := by
  rw [coeff_evaluate,coeff_evaluate]
  refine Finset.sum_congr rfl fun w _ => S.term_strict (hb w) hx hy w ?_ he
  rintro i rfl
  exact h₁ i

end Hilbert16.Flags.Spectrum

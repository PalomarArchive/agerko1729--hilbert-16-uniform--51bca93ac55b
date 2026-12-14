module

public import Hilbert16.Flags.Parent

@[expose] public section

/-!
# Residual of the finite implicit expansion (Proposition 7.44)

Truncate the unknowns, Taylor coefficients and Taylor words at a
real exponent ceiling. Every coefficient of the resulting polynomial
residual below the ceiling vanishes exactly.
-/

noncomputable section
open Set
namespace Hilbert16.Flags
open Exponent

namespace Series
variable {n : ℕ} {R : Type*} [CommRing R]

def clip (T : Finset (Exponent n)) (x : Series n R) : Series n R :=
  ∑ a ∈ T, single a (x.coeff a)

@[simp] theorem coeff_clip (T : Finset (Exponent n)) (x : Series n R) (a : Exponent n) :
    (clip T x).coeff a = if a ∈ T then x.coeff a else 0 := by
  simp [clip,coeff_sum,coeff_single]

theorem support_clip (T : Finset (Exponent n)) (x : Series n R) :
    (clip T x).support ⊆ x.support :=
  fun _ h he => h (by simp [he])

theorem finite_clip (T : Finset (Exponent n)) (x : Series n R) : (clip T x).support.Finite :=
  T.finite_toSet.subset fun a h => Classical.byContradiction fun he =>
    h (by simp [show a ∉ T from he])

end Series

namespace Spectrum
variable {n : ℕ} {I R : Type*} [CommRing R]

theorem term_congr₂ (S : Spectrum n) {X Y : I → Series n R} {b c : Series n R}
    (hb : S.On b) (hc : S.On c) (hx : ∀ i, S.Increment (X i))
    (hy : ∀ i, S.Increment (Y i)) (w : List I) {a : Exponent n}
    (hbc : ∀ p ≤ a, b.coeff p = c.coeff p)
    (he : ∀ i p, p ≤ a → (X i).coeff p = (Y i).coeff p) :
    (term b X w).coeff a = (term c Y w).coeff a := by
  induction w generalizing a with
  | nil => exact hbc _ le_rfl
  | cons i w ih =>
    rw [term,term,S.coeff_mul (hx i).1 (S.term_on hb hx w),
      S.coeff_mul (hy i).1 (S.term_on hc hy w)]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h₁,h₂,hh⟩ := S.mem_splits.mp hp
    have h₁' : p.1 ≤ a := hh ▸ le_add_of_nonneg_right (S.nonneg h₂)
    have h₂' : p.2 ≤ a := hh ▸ le_add_of_nonneg_left (S.nonneg h₁)
    rw [he _ _ h₁',ih (fun q hq => hbc q (hq.trans h₂')) (fun j q hq => he j q (hq.trans h₂'))]

variable (S : Spectrum 1)

theorem finite_below (κ : ℝ) : {a : Exponent 1 | a ∈ S.M ∧ head a < κ}.Finite := by
  refine ((S.tree.1 κ).image rate).subset ?_
  exact fun a ha => ⟨head a,⟨mem_image_of_mem _ ha.1,ha.2.le⟩,rate_head a⟩

def below (κ : ℝ) : Finset (Exponent 1) := (S.finite_below κ).toFinset

theorem mem_below {κ : ℝ} {a : Exponent 1} : a ∈ S.below κ ↔ a ∈ S.M ∧ head a < κ :=
  Set.Finite.mem_toFinset _

def truncate (κ : ℝ) (x : Series 1 R) : Series 1 R := Series.clip (S.below κ) x

theorem on_truncate {x : Series 1 R} (hx : S.On x) (κ : ℝ) : S.On (S.truncate κ x) :=
  (Series.support_clip _ _).trans hx

theorem increment_truncate {x : Series 1 R} (hx : S.Increment x) (κ : ℝ) :
    S.Increment (S.truncate κ x) :=
  ⟨S.on_truncate hx.1 κ,fun a ha => by simp [truncate,hx.2 a ha]⟩

theorem coeff_truncate {x : Series 1 R} (hx : S.On x) {κ : ℝ} {a : Exponent 1}
    (ha : head a < κ) : (S.truncate κ x).coeff a = x.coeff a := by
  by_cases hh : x.coeff a = 0
  · simp [truncate,hh]
  · simp [truncate,S.mem_below.mpr ⟨hx hh,ha⟩]

def budget (I : Type*) [Finite I] (κ : ℝ) : Finset (List I) := by
  classical
  exact (S.below κ).biUnion (S.words I)

theorem words_subset_budget [Finite I] {κ : ℝ} {a : Exponent 1}
    (ha : head a < κ) : S.words I a ⊆ S.budget I κ := by
  classical
  intro w hw
  exact Finset.mem_biUnion.mpr ⟨a,S.mem_below.mpr ⟨S.mem_of_permits (S.mem_words.mp hw),ha⟩,hw⟩

def polynomial (κ : ℝ) (W : Finset (List I)) (B : List I → Series 1 R)
    (X : I → Series 1 R) : Series 1 R :=
  ∑ w ∈ W, term (S.truncate κ (B w)) (fun j => S.truncate κ (X j)) w

theorem coeff_polynomial [Finite I] {B : List I → Series 1 R} {X : I → Series 1 R}
    (hb : ∀ w, S.On (B w)) (hx : ∀ i, S.Increment (X i))
    {κ : ℝ} {W : Finset (List I)} (hW : S.budget I κ ⊆ W) {a : Exponent 1}
    (ha : head a < κ) : (S.polynomial κ W B X).coeff a = (S.evaluate B X).coeff a := by
  have ht (p : Exponent 1) (hp : p ≤ a) : head p < κ :=
    lt_of_le_of_lt (le_of_not_gt (fun h => hp.not_gt (head_lt_head.mp h))) ha
  rw [polynomial,S.coeff_evaluate_of_subset hb hx a W ((S.words_subset_budget ha).trans hW),
    Series.coeff_sum,Series.coeff_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact S.term_congr₂ (S.on_truncate (hb w) κ) (hb w) (fun j => S.increment_truncate (hx j) κ)
    hx w (fun p hp => S.coeff_truncate (hb w) (ht p hp))
    (fun j p hp => S.coeff_truncate (hx j).1 (ht p hp))

variable [Fintype I] (J : Matrix I I R) (B : I → List I → Series 1 R)

def residual (κ : ℝ) (W : Finset (List I)) (X : I → Series 1 R) (i : I) : Series 1 R :=
  mix J (fun j => S.truncate κ (X j)) i + S.polynomial κ W (B i) X

theorem coeff_residual {X : I → Series 1 R} (hx : ∀ i, S.Increment (X i))
    (he : S.Equation J B X) (hb : ∀ i w, S.On (B i w))
    {κ : ℝ} {W : Finset (List I)} (hW : S.budget I κ ⊆ W) (i : I) {a : Exponent 1}
    (ha : head a < κ) : (S.residual J B κ W X i).coeff a = 0 := by
  have ht : (fun j => (S.truncate κ (X j)).coeff a) = fun j => (X j).coeff a :=
    funext fun j => S.coeff_truncate (hx j).1 ha
  rw [residual,Series.coeff_add,coeff_mix,ht,← coeff_mix,S.coeff_polynomial (hb i) hx hW ha,
    ← Series.coeff_add,he i,Series.coeff_zero]

theorem implicitRoot_residual [DecidableEq I] (hJ : IsUnit J.det) (h : S.Regular B)
    {κ : ℝ} {W : Finset (List I)} (hW : S.budget I κ ⊆ W) (i : I) {a : Exponent 1}
    (ha : head a < κ) : (S.residual J B κ W (S.implicitRoot J B) i).coeff a = 0 :=
  S.coeff_residual J B (S.implicitRoot_increment J B) (S.implicitRoot_eq J B hJ h) h.supports hW i ha

end Spectrum
end Hilbert16.Flags

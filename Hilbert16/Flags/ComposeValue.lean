module

public import Hilbert16.Flags.CoefficientRoot

@[expose] public section

/-!
# The residual of a finite substitution

The coefficient operator is defined before choosing an order.
Its evaluation through the ceiling agrees with the substituted
finite polynomial up to terms of order at least the ceiling.
-/

noncomputable section
namespace Hilbert16.Flags.Spectrum
open Exponent FiniteSeries
variable {R T I : Type*} [CommRing R] [CommRing T] [Fintype I]
  (S : Spectrum 1) (B : List I → Series 1 R) (X : I → Series 1 R)
  (κ : ℝ) (W : Finset (List I))

def substituted : FiniteSeries 1 R :=
  ∑ w ∈ W, cut (S.below κ) (B w) * (w.map (fun j => cut (S.below κ) (X j))).prod

omit [Fintype I] in
theorem toSeries_substituted :
    toSeries 1 R (S.substituted B X κ W) = S.polynomial κ W B X := by
  simp only [substituted,map_sum,map_mul,toSeries_cut,map_list_prod,List.map_map,
    Function.comp_def,polynomial,term_eq,truncate]

def excess : FiniteSeries 1 R := S.substituted B X κ W - cut (S.below κ) (S.evaluate B X)

variable {κ W}

theorem excess_lower (hb : ∀ w, S.On (B w)) (hx : ∀ j, S.Increment (X j))
    (hw : S.budget I κ ⊆ W) {a : Exponent 1} (ha : a ∈ (S.excess B X κ W).coeff.support) :
    κ ≤ head a := by
  by_contra! he
  apply Finsupp.mem_support_iff.mp ha
  rw [← coeff_toSeries,excess,map_sub,toSeries_substituted,toSeries_cut,Series.coeff_sub,
    S.coeff_polynomial hb hx hw he,← truncate,S.coeff_truncate (S.evaluate_on B X) he,sub_self]

omit [Fintype I] in
theorem polynomial_mem (H : Subring R)
    (hb : ∀ w ∈ W, ∀ a ∈ S.below κ, (B w).coeff a ∈ H)
    (hx : ∀ i, ∀ a ∈ S.below κ, (X i).coeff a ∈ H) :
    S.polynomial κ W B X ∈ Series.over 1 H :=
  (Series.over 1 H).sum_mem fun w hw =>
    term_mem_over H (Series.clip_mem_over _ _ _ (hb w hw)) (fun i => Series.clip_mem_over _ _ _ (hx i)) w

theorem excess_mem (H : Subring R) (hb : ∀ w, S.On (B w)) (hx : ∀ j, S.Increment (X j))
    (hw : S.budget I κ ⊆ W)
    (hb' : ∀ w ∈ W, ∀ a ∈ S.below κ, (B w).coeff a ∈ H)
    (hx' : ∀ i, ∀ a ∈ S.below κ, (X i).coeff a ∈ H) (a : Exponent 1) :
    (S.excess B X κ W).coeff a ∈ H := by
  rw [← coeff_toSeries,excess,map_sub,toSeries_substituted,toSeries_cut,Series.coeff_sub]
  have hp := S.polynomial_mem B X H hb' hx'
  refine H.sub_mem (hp a) (Series.clip_mem_over H _ _ (fun t ht => ?_) a)
  rw [← S.coeff_polynomial hb hx hw (S.mem_below.mp ht).2]
  exact hp t

variable (φ : R →+* T) (χ : Multiplicative (Exponent 1) →* T)

theorem evaluate_excess :
    FiniteSeries.evaluate φ χ (S.excess B X κ W) =
      (∑ w ∈ W, S.value φ χ κ (B w) * (w.map (fun j => S.value φ χ κ (X j))).prod) -
        S.value φ χ κ (S.evaluate B X) := by
  simp only [excess,substituted,value,map_sub,map_sum,map_mul,map_list_prod,List.map_map,
    Function.comp_def]

theorem subst_bound (G : Grade T) (hb : ∀ w, S.On (B w)) (hx : ∀ j, S.Increment (X j))
    (hw : S.budget I κ ⊆ W) (hχ : ∀ p, G.holds (head p) (χ (.ofAdd p)))
    (hb' : ∀ w ∈ W, ∀ a ∈ S.below κ, (B w).coeff a ∈ G.slow φ)
    (hx' : ∀ i, ∀ a ∈ S.below κ, (X i).coeff a ∈ G.slow φ) :
    G.holds κ ((∑ w ∈ W, S.value φ χ κ (B w) * (w.map (fun j => S.value φ χ κ (X j))).prod) -
      S.value φ χ κ (S.evaluate B X)) := by
  rw [← S.evaluate_excess B X,FiniteSeries.evaluate_sum]
  exact G.sum fun p hp => G.weaken (G.left (S.excess_mem B X _ hb hx hw hb' hx' p) (hχ p))
    (S.excess_lower B X hb hx hw hp)

def compose (C : List I → R) (X : I → Series 1 R) : Series 1 R :=
  S.evaluate (fun w => Series.single 0 (C w)) X

theorem compose_zero (C : List I → R) (hx : ∀ j, S.Increment (X j)) :
    (S.compose C X).coeff 0 = C [] := by
  rw [compose,S.coeff_evaluate_zero (fun w => S.on_single (C w)) hx]
  simp

theorem compose_coeff (C : List I → R) (a : Exponent 1) :
    (S.compose C X).coeff a = ∑ w ∈ S.words I a, C w * ((w.map X).prod).coeff a := by
  simp only [compose,coeff_evaluate,term_eq,Series.coeff_single_mul,sub_zero]

theorem value_single (hκ : 0 < κ) (c : R) : S.value φ χ κ (Series.single 0 c) = φ c := by
  rw [value_eq,Finset.sum_eq_single 0]
  · simp
  · intro a _ ha
    simp [ha]
  · exact fun h => (h (S.mem_below.mpr ⟨S.M.zero_mem,hκ⟩)).elim

theorem compose_bound (G : Grade T) (C : List I → R) (hx : ∀ j, S.Increment (X j))
    (hw : S.budget I κ ⊆ W) (hκ : 0 < κ) (hχ : ∀ p, G.holds (head p) (χ (.ofAdd p)))
    (hc : ∀ w ∈ W, C w ∈ G.slow φ) (hx' : ∀ i, ∀ a ∈ S.below κ, (X i).coeff a ∈ G.slow φ) :
    G.holds κ ((∑ w ∈ W, φ (C w) * (w.map (fun j => S.value φ χ κ (X j))).prod) -
      S.value φ χ κ (S.compose C X)) := by
  have h := S.subst_bound (fun w => Series.single 0 (C w)) X φ χ G
    (fun w => S.on_single (C w)) hx hw hχ
    (fun w hw a _ => Series.single_mem_over (G.slow φ) 0 (hc w hw) a) hx'
  simpa only [S.value_single φ χ hκ,compose] using h

end Hilbert16.Flags.Spectrum

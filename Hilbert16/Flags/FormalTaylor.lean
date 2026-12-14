module

public import Hilbert16.Flags.Convolution
public import Mathlib.RingTheory.HahnSeries.HEval

@[expose] public section

/-!
# Formal Taylor operations at a positive increment

The powers that contribute to a given coefficient form a finite
set independent of the outer power series. The resulting support
is still left-finite at every prefix.
-/

noncomputable section
open Set
namespace Hilbert16.Flags.Series
open HahnSeries.SummableFamily
variable {n : ℕ} {R : Type*} [CommRing R] {x : Series n R}

theorem Positive.orderTop (h : x.Positive) : 0 < x.val.orderTop := by
  by_cases hz : x.val = 0
  · rw [hz,HahnSeries.orderTop_zero]
    exact WithTop.top_pos
  · apply (HahnSeries.zero_lt_orderTop_iff hz).mpr
    by_contra! he
    exact hz (HahnSeries.coeff_order_eq_zero.mp (h _ he))

theorem Positive.pos (h : x.Positive) {a : Exponent n} (ha : a ∈ x.support) : 0 < a :=
  lt_of_not_ge fun he => ha (h a he)

theorem Positive.generated (h : x.Positive) :
    TreeSupport (AddSubmonoid.closure x.support : Set (Exponent n)) :=
  x.tree.closure fun _ ha => (h.pos ha).le

theorem Positive.generated_nonnegative (h : x.Positive) {a : Exponent n}
    (ha : a ∈ AddSubmonoid.closure x.support) : 0 ≤ a := by
  induction ha using AddSubmonoid.closure_induction_left with
  | zero => exact le_rfl
  | add_left b hb c _ hc => exact add_nonneg (h.pos hb).le hc

theorem Positive.finite_powers (h : x.Positive) (a : Exponent n) :
    {k : ℕ | (x^k).coeff a ≠ 0}.Finite :=
  pow_finite_co_support h.orderTop a

def degrees (h : x.Positive) (a : Exponent n) : Finset ℕ := (h.finite_powers a).toFinset

theorem mem_degrees (h : x.Positive) (a : Exponent n) (k : ℕ) :
    k ∈ degrees h a ↔ (x^k).coeff a ≠ 0 := Set.Finite.mem_toFinset _

theorem Positive.taylor_support (h : x.Positive) (f : PowerSeries R) :
    (PowerSeries.heval x.val f).support ⊆ AddSubmonoid.closure x.support := by
  rw [PowerSeries.heval_apply]
  apply support_hsum_subset.trans
  apply iUnion_subset
  intro k
  rw [powerSeriesFamily_of_orderTop_pos h.orderTop]
  exact (HahnSeries.support_smul_subset _ _).trans (support_pow_subset_closure _ k)

def taylor (h : x.Positive) : PowerSeries R →+* Series n R :=
  (PowerSeries.heval x.val).toRingHom.codRestrict (seriesRing n R)
    (fun f => h.generated.mono (h.taylor_support f))

theorem taylor_nonnegative (h : x.Positive) (f : PowerSeries R) : (taylor h f).Nonnegative :=
  fun _ ha => Classical.byContradiction fun hh => ha.not_ge
    (h.generated_nonnegative (h.taylor_support f hh))

theorem coeff_taylor (h : x.Positive) (f : PowerSeries R) (a : Exponent n) :
    (taylor h f).coeff a = ∑ k ∈ degrees h a, PowerSeries.coeff k f * (x^k).coeff a := by
  change (PowerSeries.heval x.val f).coeff a = _
  rw [PowerSeries.heval_apply, coeff_hsum_eq_sum_of_subset (t := degrees h a)]
  · apply Finset.sum_congr rfl
    intro k _
    rw [powerSeriesFamily_of_orderTop_pos h.orderTop, HahnSeries.coeff_smul]
    rfl
  · intro k hk
    change ((powerSeriesFamily x.val f) k).coeff a ≠ 0 at hk
    rw [powerSeriesFamily_of_orderTop_pos h.orderTop, HahnSeries.coeff_smul] at hk
    exact (mem_degrees h a k).mpr (fun he => hk (by
      change (x.val ^ k).coeff a = 0 at he
      simp [he]))

@[simp] theorem coeff_taylor_zero (h : x.Positive) (f : PowerSeries R) :
    (taylor h f).coeff 0 = PowerSeries.constantCoeff f :=
  PowerSeries.coeff_heval_zero x.val f

theorem Positive.geometric_support (h : x.Positive) :
    (powers x.val).hsum.support ⊆ AddSubmonoid.closure x.support := by
  apply support_hsum_subset.trans
  apply iUnion_subset
  intro k
  rw [powers_of_orderTop_pos h.orderTop]
  exact support_pow_subset_closure _ k

def geometric (h : x.Positive) : Series n R :=
  ⟨(powers x.val).hsum, h.generated.mono h.geometric_support⟩

theorem geometric_nonnegative (h : x.Positive) : (geometric h).Nonnegative :=
  fun _ ha => Classical.byContradiction fun hh => ha.not_ge
    (h.generated_nonnegative (h.geometric_support hh))

theorem mul_geometric (h : x.Positive) : (1-x) * geometric h = 1 :=
  Subtype.ext (one_sub_self_mul_hsum_powers h.orderTop)

theorem coeff_geometric (h : x.Positive) (a : Exponent n) :
    (geometric h).coeff a = ∑ k ∈ degrees h a, (x^k).coeff a := by
  change (powers x.val).hsum.coeff a = _
  rw [coeff_hsum_eq_sum_of_subset (t := degrees h a)]
  · apply Finset.sum_congr rfl
    intro k _
    rw [powers_of_orderTop_pos h.orderTop]
    rfl
  · intro k hk
    change ((powers x.val) k).coeff a ≠ 0 at hk
    rw [powers_of_orderTop_pos h.orderTop] at hk
    exact (mem_degrees h a k).mpr hk

end Hilbert16.Flags.Series

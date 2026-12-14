module

public import Hilbert16.Transfer.One.Column

@[expose] public section

/-! Passage from the layer approximation (9.50) to a
collar expansion with coefficients independent of the budget. -/

noncomputable section

open Filter Topology
namespace Hilbert16.Transfer.One
open Expansion

variable {X : Type*} {l : Filter X} {V W : X → ℝ} {Q F : X → ℂ} {ρ c d B δ γ : ℝ}

abbrev Columns (X : Type*) := ℕ → ℕ → ℕ → X → ℂ
abbrev Rows (X : Type*) := ℕ → ℕ → X → ℂ

def frozen (a : ℝ) (Q : X → ℂ) (g : Columns X) : Rows X :=
  fun k j => Cutoff.frozen a Q (g k j)

def smooth (P : ℕ → Cutoff ρ) (W : X → ℝ) (Q : X → ℂ) (g : Columns X) : Rows X :=
  fun k j => (P k).smooth W Q (g k j)

def row (Q : X → ℂ) (g : Rows X) (k : ℕ) : X → ℂ :=
  ∑ j ∈ Finset.range (k+1), Q^j * g k j

def rows (γ : ℝ) (Q : X → ℂ) (g : Rows X) (K : ℕ) : X → ℂ :=
  ∑ k ∈ Finset.range (K+1), weight Q (-((k:ℝ)*γ)) * row Q g k

/-- The Gevrey approximation of Lemma 9.29, on a filter.
The constant and decreased exponential rate may depend on a. -/
def Approximates (l : Filter X) (γ : ℝ) (Q : X → ℂ) (g : Columns X) (F : X → ℂ) : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x in l,
    ‖(F-rows γ Q (frozen a Q g) K) x‖ ≤
      B*((1+‖Q x‖)^N * Real.exp (-(((K:ℝ)+1)*γ)*(Q x).re) + Real.exp (-c*‖Q x‖))

def Bounded (l : Filter X) (P : ℕ → Cutoff ρ) (g : Columns X) : Prop :=
  ∀ k j, j ≤ k → (P k).Bounds l (g k j)

def child (γ : ℝ) (H Q : X → ℂ) (g : Rows X) (k : ℕ) :=
  weight H (-((k:ℝ)*γ)) * row Q g k

variable {g : Columns X} {P : ℕ → Cutoff ρ} {H Z : X → ℂ} {K : ℕ}

lemma rows_split (hq : ∀ x, Q x = ρ * Z x + H x) (γ : ℝ) (g : Rows X) (K : ℕ) :
    rows γ Q g K = ∑ k ∈ Finset.range (K+1), weight Z (-((k:ℝ)*γ*ρ)) * child γ H Q g k := by
  unfold rows child
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  congr 1
  ext x
  simp only [weight,hq,Pi.mul_apply,← Complex.exp_add,Complex.ofReal_neg,Complex.ofReal_mul]
  congr 1
  ring

lemma Rates.compare_rows (R : Rates l V W Q ρ) (hγ : 0 ≤ γ) (hg : Bounded l P g) (K : ℕ) (d : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Estimate l V
      (rows γ Q (smooth P W Q g) K - rows γ Q (frozen a Q g) K) d := by
  have h : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ k ∈ Finset.range (K+1), a*(2*ρ) ≤ (P k).δ := by
    refine (eventually_all_finset _).mpr fun k _ => ?_
    have hp : 0 < 2*ρ := mul_pos two_pos R.pos
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (div_pos (P k).pos hp))] with a ha
    exact (le_div_iff₀ hp).mp ha.le
  filter_upwards [h,self_mem_nhdsWithin] with a ha hp
  unfold rows
  rw [← Finset.sum_sub_distrib]
  refine Estimate.sum fun k hk => ?_
  rw [← mul_sub]
  refine Estimate.mul_bounded ?_ (R.bounded (mul_nonneg (Nat.cast_nonneg _) hγ))
  unfold row
  rw [← Finset.sum_sub_distrib]
  refine Estimate.sum fun j hj => ?_
  rw [← mul_sub]
  have hh := (P k).compare R (hg k j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hp (ha _ hk)
  exact (R.flat hh (d+1)).mul_subexponential (R.growth.pow (R.large.eventually_ge_atTop 0) j) (lt_add_one _)

theorem Rates.extract (R : Rates l V W Q ρ) (hγ : 0 < γ) (hg : Bounded l P g)
    (he : Approximates l γ Q g F) (hd : d < ((K:ℝ)+1)*γ*ρ) :
    Estimate l V (F-rows γ Q (smooth P W Q g) K) d := by
  obtain ⟨N,hN⟩ := he K
  obtain ⟨a,⟨B,c,hc,h⟩,ha⟩ := (hN.and (R.compare_rows hγ.le hg K d)).exists
  have hr := R.error hc (mul_pos (show 0 < (K:ℝ)+1 by positivity) hγ) hd N h
  simpa only [sub_sub_sub_cancel_right] using hr.sub ha

end Hilbert16.Transfer.One


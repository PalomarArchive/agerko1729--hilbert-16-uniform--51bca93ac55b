module

public import Hilbert16.Elimination.Factors

@[expose] public section

/-!
# Choosing the depth once (§§8.25–8.26)

An estimate holds for every sufficiently large Taylor depth
and, for each such depth, at all sufficiently late anchors.
In particular the anchor threshold can depend on the depth.
Finite intersections of these conditions give a *single*
depth for all requests. No diagonal sequence of formulas
depending on the anchor is used.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {ι : Type*} (l : Filter ι)

def depths : Filter (ℕ × ι) := atTop.bind fun n => map (Prod.mk n) l

theorem at_depth {p : ℕ × ι → Prop} :
    (∀ᶠ q in depths l, p q) ↔ (∀ᶠ n in atTop, ∀ᶠ i in l, p (n,i)) := eventually_bind

theorem anchors : Tendsto Prod.snd (depths l) l :=
  fun _ h => (at_depth l).mpr (Eventually.of_forall fun _ => h)

theorem orders : Tendsto Prod.fst (depths l) atTop :=
  fun _ h => (at_depth l).mpr (Eventually.mono h fun _ hi => Eventually.of_forall fun _ => hi)

theorem choose {J : Type*} [Finite J] {p : J → ℕ × ι → Prop}
    (h : ∀ j, ∀ᶠ q in depths l, p j q) : ∃ n, ∀ᶠ i in l, ∀ j, p j (n,i) :=
  ((at_depth l).mp (eventually_all.mpr h)).exists

variable {l} (D : Floor l)

abbrev lifts := D.pull (anchors l)

variable {E : Type*} [NormedAddCommGroup E] {v : ℕ × ι → E}

/-- Constants chosen after the depth cost one extra power.
The exponent itself must have been fixed before the depth. -/
theorem uniform_bound {k : ℕ}
    (h : ∀ᶠ n in atTop, ∃ C : ℝ, ∀ᶠ i in l, ‖v (n,i)‖ * D.r i ^ k ≤ C) :
    (lifts D).Moderate v := by
  refine ⟨k+1,1,one_pos,(at_depth l).mpr ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨C,hC⟩ := hn
  have ht : Tendsto (fun i => C*D.r i) l (𝓝 0) := by simpa using D.zero.const_mul C
  filter_upwards [D.pos,hC,ht.eventually (eventually_le_nhds zero_lt_one)] with i hi hc ht
  change ‖v (n,i)‖ * D.r i^(k+1) ≤ 1
  rw [pow_succ,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc hi.le).trans ht

/-- A remainder of increasing order, allowing constants
depending arbitrarily on the depth. -/
theorem uniform_error {e : ℕ → ℕ} (he : Tendsto e atTop atTop)
    (h : ∀ᶠ n in atTop, ∃ C : ℝ, ∀ᶠ i in l, ‖v (n,i)‖ ≤ C * D.r i ^ e n) :
    (lifts D).Negligible v := by
  intro k
  apply (at_depth l).mpr
  filter_upwards [h,he.eventually_ge_atTop (k+1)] with n hn he
  obtain ⟨C,hC⟩ := hn
  have ht : Tendsto (fun i => |C| * D.r i) l (𝓝 0) := by simpa using D.zero.const_mul |C|
  filter_upwards [D.valid,hC,ht.eventually (eventually_le_nhds zero_lt_one)] with i hi hc ht
  calc
    _ ≤ C * D.r i ^ e n := hc
    _ ≤ |C| * D.r i^(k+1) := mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one hi.1.le hi.2 he)
      (pow_nonneg hi.1.le _) (abs_nonneg _)
    _ ≤ _ := by
      rw [pow_succ',← mul_assoc]
      exact mul_le_of_le_one_left (pow_nonneg hi.1.le _) ht

theorem enough {J : Type*} [Finite J] {f : J → ℕ × ι → E}
    (h : ∀ j, (lifts D).Negligible (f j)) (k : J → ℕ) (N : ℕ) :
    ∃ n, N ≤ n ∧ ∀ᶠ i in l, ∀ j, ‖f j (n,i)‖ ≤ D.r i ^ k j := by
  have ht := (at_depth l).mp (eventually_all.mpr fun j => h j (k j))
  exact ((eventually_ge_atTop N).and ht).exists

end Hilbert16.Reexpansion

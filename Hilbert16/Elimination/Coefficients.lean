module

public import Hilbert16.Elimination.Multiplicity

@[expose] public section

/-!
# Weighted coefficient function (§8.5)

Take L = m!. Powers are positive even integers. Thus relative
bounds for H control every normalized coefficient, with no sign
condition on the width.
-/

noncomputable section
open Polynomial Filter Set Topology
namespace Hilbert16.Elimination

def power (m j : ℕ) := 2 * (m.factorial / (m-j))

theorem power_weight {m j : ℕ} (hj : j < m) :
    (m-j) * power m j = 2 * m.factorial := by
  unfold power
  rw [mul_left_comm,Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) (by omega))]

theorem power_pos {m j : ℕ} (hj : j < m) : 0 < power m j := by
  have := power_weight hj
  apply Nat.pos_of_ne_zero
  intro he
  rw [he,mul_zero] at this
  have := Nat.factorial_pos m
  omega

theorem power_even (m j : ℕ) : Even (power m j) := ⟨_,two_mul _⟩

/-- H in Lemma 8.8. The centre guarantees that the missing term
of degree m-1 vanishes. -/
def mass (m : ℕ) (c : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range (m-1), c j ^ power m j

def quotients (m : ℕ) (c : ℕ → ℝ) (s : ℝ) (j : ℕ) : ℝ := c j / s ^ (m-j)

variable {m j : ℕ} {c : ℕ → ℝ}

theorem member_le_mass (hj : j < m-1) :
    |c j| ^ power m j ≤ mass m c := by
  rw [(power_even m j).pow_abs]
  exact Finset.single_le_sum (fun i _ => (power_even m i).pow_nonneg (c i)) (Finset.mem_range.mpr hj)

theorem mass_rescale (m : ℕ) (c : ℕ → ℝ) (s : ℝ) :
    mass m (quotients m c s) = mass m c / s ^ (2*m.factorial) := by
  unfold mass quotients
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [div_pow,← pow_mul,power_weight (by have := Finset.mem_range.mp hi; omega),div_eq_mul_inv]

theorem mass_pos_iff : 0 < mass m c ↔ ∃ j < m-1, c j ≠ 0 := by
  constructor
  · intro h
    by_contra! hn
    have he : mass m c = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi := Finset.mem_range.mp hi
      rw [hn i hi,zero_pow (power_pos (by omega)).ne']
    exact h.ne' he
  · rintro ⟨j,hj,hn⟩
    exact (pow_pos (abs_pos.mpr hn) _).trans_le (member_le_mass hj)

theorem bounded_coeff {B : ℝ} (hj : j < m-1) (h : mass m c ≤ B) :
    |c j| ≤ max 1 B := by
  rcases le_total |c j| 1 with hh | hh
  · exact hh.trans (le_max_left _ _)
  have hp : |c j| ≤ |c j| ^ power m j :=
    le_self_pow₀ hh (power_pos (by omega)).ne'
  exact hp.trans ((member_le_mass hj).trans (h.trans (le_max_right _ _)))

theorem mass_tendsto {X : Type*} {l : Filter X} {b : X → ℕ → ℝ}
    (hb : ∀ j < m-1, Tendsto (fun x => b x j) l (𝓝 (c j))) :
    Tendsto (fun x => mass m (b x)) l (𝓝 (mass m c)) :=
  tendsto_finsetSum _ fun j hj => (hb j (Finset.mem_range.mp hj)).pow _

/-- Any limit of the normalized quotients has a nonzero lower
coefficient when the normalized mass is bounded away from zero. -/
theorem survives {X : Type*} {l : Filter X} [l.NeBot] {b : X → ℕ → ℝ} {s : X → ℝ}
    (hb : ∀ j < m-1, Tendsto (fun x => quotients m (b x) (s x) j) l (𝓝 (c j)))
    {κ : ℝ} (hk : 0 < κ) (hu : ∀ᶠ x in l, κ ≤ mass m (b x) / s x ^ (2*m.factorial)) :
    ∃ j < m-1, c j ≠ 0 := by
  apply mass_pos_iff.mp
  apply hk.trans_le
  exact ge_of_tendsto (mass_tendsto hb) (hu.mono fun x hx => by rwa [mass_rescale])

/-- Sequential compactness supplies limiting values. Convergence
as analytic germs on a whole box requires additional estimates. -/
theorem quotients_subseq {b : ℕ → ℕ → ℝ} {s : ℕ → ℝ} {B : ℝ}
    (h : ∀ᶠ n in atTop, mass m (b n) / s n ^ (2*m.factorial) ≤ B) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ), StrictMono φ ∧
      ∀ j < m-1, Tendsto (fun n => quotients m (b (φ n)) (s (φ n)) j) atTop (𝓝 (c j)) := by
  let C := max 1 B
  let u := fun (n : ℕ) (j : Fin (m-1)) => quotients m (b n) (s n) j
  have hh : ∀ᶠ n in atTop, u n ∈ Icc (fun _ => -C) (fun _ => C) := by
    filter_upwards [h] with n hn
    rw [← mass_rescale] at hn
    have hu (j : Fin (m-1)) := abs_le.mp (bounded_coeff j.isLt hn)
    exact ⟨fun j => (hu j).1,fun j => (hu j).2⟩
  obtain ⟨v,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq' hh.frequently
  let c := fun j => if h : j < m-1 then v ⟨j,h⟩ else 0
  refine ⟨φ,c,hφ,fun j hj => ?_⟩
  simpa [c,hj,u] using (tendsto_pi_nhds.mp hv ⟨j,hj⟩)

end Hilbert16.Elimination

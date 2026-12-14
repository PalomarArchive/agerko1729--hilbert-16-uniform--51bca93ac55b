module

public import Hilbert16.Elimination.DividedBound
public import Hilbert16.Elimination.Moderate

@[expose] public section

/-!
# The dominant transverse term (§8.89, step 6)

If the mass is of strictly smaller size than the transverse
power, all the lower Taylor coefficients disappear. This
applies both to a visible centre with smaller width and to
a centre negligible at the transverse floor.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {ι : Type*} {l : Filter ι} {m : ℕ}

theorem coeff_zero {b : ι → ℕ → ℝ} (h : Tendsto (fun i => mass m (b i)) l (𝓝 0))
    {j : ℕ} (hj : j < m-1) : Tendsto (fun i => b i j) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.eventually (eventually_lt_nhds (pow_pos hε (power m j)))] with i hi
  rw [Real.dist_eq,sub_zero]
  exact lt_of_not_ge fun hn => hi.not_ge
    ((pow_le_pow_left₀ hε.le hn _).trans (member_le_mass hj))

namespace Centre
variable (D : Centre l m) {r s : ι → ℝ} {u : ℝ}

def principal (v : ℝ) := D.g*(v/D.g)^m/m.factorial

theorem principal_nonzero (hv : u ≠ 0) : D.principal u ≠ 0 :=
  div_ne_zero (mul_ne_zero D.hg (pow_ne_zero _ (div_ne_zero hv D.hg))) (by positivity)

theorem dominant (hu : Tendsto (fun i => D.w i / r i) l (𝓝 u))
    (h : Tendsto (fun i => D.H i / r i^(2*m.factorial)) l (𝓝 0)) :
    Tendsto (fun i => D.field i / r i^m) l (𝓝 (D.principal u)) := by
  have h₁ : Tendsto (fun i => mass m (quotients m (D.c i) (r i))) l (𝓝 0) := by
    simp_rw [mass_rescale]
    exact h
  have h₂ := D.rescale (c := fun _ => 0) (fun _ hj => coeff_zero h₁ hj) hu
  simpa [leading_eval,value,principal] using h₂

/-- The normalized mass disappears when the centre width
is smaller and the corresponding unit is bounded. -/
theorem narrow {M : ℝ} (hs : ∀ᶠ i in l, s i ≠ 0)
    (hb : ∀ᶠ i in l, ‖D.H i / s i^(2*m.factorial)‖ ≤ M)
    (h : Tendsto (fun i => s i / r i) l (𝓝 0)) :
    Tendsto (fun i => D.H i / r i^(2*m.factorial)) l (𝓝 0) := by
  have h₁ := h.pow (2*m.factorial)
  rw [zero_pow (by positivity)] at h₁
  have ht := h₁.zero_mul_isBoundedUnder_le ⟨M,hb⟩
  refine ht.congr' ?_
  filter_upwards [hs] with i hi
  rw [div_pow,div_mul_div_comm,mul_comm (r i ^ _),mul_div_mul_left _ _ (pow_ne_zero _ hi)]

end Centre

namespace Floor
variable {D : Floor l} {f : ι → ℝ}

theorem Negligible.zero (h : D.Negligible f) : Tendsto f l (𝓝 0) := by
  apply squeeze_zero_norm' _ D.zero
  simpa only [pow_one] using h 1

theorem Visible.pow (h : D.Visible f) (k : ℕ) : D.Visible (fun i => f i ^ k) := by
  obtain ⟨n,c,hc,he⟩ := h
  refine ⟨n*k,c^k,pow_pos hc k,?_⟩
  filter_upwards [D.pos,he] with i hp hi
  rw [pow_mul,← mul_pow,norm_pow]
  exact pow_le_pow_left₀ (by positivity) hi _

theorem Negligible.div {g : ι → ℝ} (h : D.Negligible f) (k : D.Visible g) :
    D.Negligible (fun i => f i / g i) :=
  h.product k.inverse (Eventually.of_forall fun i => by rw [div_eq_mul_inv,norm_mul])

theorem visible_r (D : Floor l) : D.Visible D.r :=
  ⟨1,1,one_pos,Eventually.of_forall fun i => by simpa using le_abs_self (D.r i)⟩

end Floor

namespace Centre
variable (D : Centre l m) {L : Floor l}

theorem negligible (hw : L.Negligible D.w) (hc : L.Negligible D.H) : L.Negligible D.field := by
  intro n
  have hr := L.visible_r.pow n
  have ht := D.dominant (hw.div hr).zero (hc.div (hr.pow _)).zero
  have hh : D.principal 0 = 0 := by simp [principal,zero_pow (show m ≠ 0 by have := D.hm; omega)]
  rw [hh] at ht
  filter_upwards [ht.abs.eventually (eventually_le_nhds (by norm_num : |(0:ℝ)| < 1)),L.valid]
    with i hi hp
  rw [abs_div,abs_of_pos (pow_pos (pow_pos hp.1 n) m),div_le_one (pow_pos (pow_pos hp.1 n) m)] at hi
  refine hi.trans ?_
  have hh := pow_le_pow_of_le_one (pow_nonneg hp.1.le n) (pow_le_one₀ hp.1.le hp.2)
    (show 1 ≤ m by have := D.hm; omega)
  simpa only [pow_one] using hh

end Centre
end Hilbert16.Elimination

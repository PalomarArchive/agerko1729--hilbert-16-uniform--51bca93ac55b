module

public import Hilbert16.CauchyGreen.Band

@[expose] public section

/-! Defect comparisons under small corrections, §5.26 and (5.36). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology

/-- The uncorrected target is sufficiently large relative to the absolute error. -/
lemma compare_target {δ ρ a A x X : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (ha : |A - a| ≤ δ) (hx : |X - x| ≤ δ) (hh : 4 * δ < ρ * a) (hit : ρ * A ≤ X) :
    0 < (ρ / 2) * a ∧ (ρ / 2) * a ≤ x ∧ X ≤ 2 * x := by
  have hδ := (abs_nonneg _).trans ha
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hρ.le
  have h₂ := mul_le_mul_of_nonneg_right hρ' hδ
  have h₃ := (abs_le.mp hx).2
  constructor
  · linarith
  constructor <;> linarith

lemma compare_rate {U x X B : ℝ} (hB : 0 ≤ B) (h : X ≤ 2 * x) (hu : B * x ≤ U) :
    (B / 2) * X ≤ U := by
  linarith [mul_le_mul_of_nonneg_left h hB]

lemma compare_exponent {U x X a c c' : ℝ} (hX : 0 ≤ X) (h : X ≤ 2 * x)
    (hh : Real.log 2 ≤ (c - c') * a) (hu : Real.exp (c * a) * x ≤ U) :
    Real.exp (c' * a) * X ≤ U := by
  have he : Real.exp (c' * a) ≤ Real.exp (c * a) / 2 := by
    rw [le_div_iff₀ (by norm_num), ← Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ← Real.exp_add, Real.exp_le_exp]
    linarith
  exact (mul_le_mul_of_nonneg_right he hX).trans (compare_rate (Real.exp_pos _).le h hu)

/-- A uniform backward shift giving u − shift ≤ k exp(c u) on the whole real line. -/
def costShift (c k : ℝ) := -(Real.log (c * k) + 1) / c

lemma costShift_bound {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (u : ℝ) :
    u - costShift c k ≤ k * Real.exp (c * u) := by
  have h := Real.add_one_le_exp (Real.log (c * k) + c * u)
  rw [Real.exp_add, Real.exp_log (mul_pos hc hk)] at h
  apply (mul_le_mul_iff_right₀ hc).mp
  unfold costShift
  rw [mul_sub, mul_div_cancel₀ _ hc.ne']
  linarith

/-- Costs already include the rate and the factor 1/2 reserved in §6.8. -/
structure Defects (Ω : Set ℂ) (G : ℂ → ℂ) where
  q : ℕ
  support : Fin q → Set ℂ
  cost : Fin q → ℂ → ℝ
  c : ℝ
  k : ℝ
  hc : 0 < c
  hk : 0 < k
  exponential : ∀ i z, z ∈ Ω → z ∈ support i → k * Real.exp (c * z.re) ≤ cost i z
  defect : ∀ z ∈ Ω, ‖dbar G z‖ ≤
    ∑ i, (support i).indicator (fun v => Real.exp (-2 * cost i v)) z

namespace Defects
variable {Ω : Set ℂ} {G : ℂ → ℂ} (E : Defects Ω G)

def M := Real.exp (costShift E.c E.k)

lemma positive (i) {z : ℂ} (hz : z ∈ Ω) (hi : z ∈ E.support i) : 0 < E.cost i z :=
  (mul_pos E.hk (Real.exp_pos _)).trans_le (E.exponential i z hz hi)

lemma linear (i) {z : ℂ} (hz : z ∈ Ω) (hi : z ∈ E.support i) :
    z.re - costShift E.c E.k ≤ E.cost i z :=
  (costShift_bound E.hc E.hk _).trans (E.exponential i z hz hi)

lemma half (i) {z : ℂ} (hz : z ∈ Ω) (hi : z ∈ E.support i) :
    Real.exp (-E.cost i z) ≤ E.M * Real.exp (-z.re) := by
  rw [M, ← Real.exp_add, Real.exp_le_exp]
  linarith [E.linear i hz hi]

lemma weighted {z : ℂ} (hz : z ∈ Ω) {x : ℝ}
    (hx : ∀ i, z ∈ E.support i → x ≤ E.cost i z) :
    Real.exp x * ‖dbar G z‖ ≤ (E.q * E.M) * Real.exp (-z.re) := by
  refine (mul_le_mul_of_nonneg_left (E.defect z hz) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Fin E.q, E.M * Real.exp (-z.re) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : z ∈ E.support i
      · rw [indicator_of_mem hi, ← Real.exp_add]
        refine le_trans (Real.exp_le_exp.mpr ?_) (E.half i hz hi)
        linarith [hx i hi]
      · rw [indicator_of_notMem hi, mul_zero]
        exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    _ = _ := by simp [mul_assoc]

/-- Growth in comparison with the uncorrected side, stated without division. -/
def Dominates (L : ℂ → ℂ) : Prop :=
  ∀ i (H : ℝ), 0 < H → ∃ R, ∀ z ∈ Ω, z ∈ E.support i → R ≤ z.re →
    0 < (L z).re → H * (L z).re ≤ E.cost i z

lemma dominates_adjusted {O D : Set ℂ} {n : ℕ} {L : ℂ → ℂ} {δ : ℝ}
    (P : Adjustment O D n L δ) (hd : E.Dominates L) (i) (H : ℝ) (hH : 0 < H) :
    ∃ R, ∀ z ∈ Ω, z ∈ E.support i → R ≤ z.re →
      H * (1 + (P.func z).re) ≤ E.cost i z := by
  obtain ⟨R, hR⟩ := hd i (2 * H) (by positivity)
  refine ⟨max R (2 * H * (1 + δ) + costShift E.c E.k), fun z hz hi hr => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hr
  have h₃ : 2 * H * (L z).re ≤ E.cost i z := by
    rcases le_or_gt (L z).re 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (E.positive i hz hi).le
    exact hR z hz hi h₁ h
  linarith [E.linear i hz hi, mul_le_mul_of_nonneg_left (abs_le.mp (P.re_error z)).2 hH.le]

end Defects
end Hilbert16.CauchyGreen

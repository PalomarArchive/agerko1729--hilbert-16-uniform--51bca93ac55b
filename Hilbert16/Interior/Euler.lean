module

public import Hilbert16.Interior.AffineData
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Changing Euler clocks and relative monomial coordinates (§12.8) -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Euler

theorem analytic_power (r : ℝ) {x : ℝ} (h : 0 < x) : AnalyticAt ℝ (fun y : ℝ => y ^ r) x := by
  have he : AnalyticAt ℝ (fun y => Real.exp (Real.log y * r)) x :=
    ((analyticAt_log h).mul analyticAt_const).rexp
  exact he.congr ((eventually_gt_nhds h).mono fun y hy => (Real.rpow_def_of_pos hy r).symm)

theorem compatible {a b x : ℝ} (hx : x ≠ b) :
    |(x-a)/(x-b)| ≤ 2 ∨
      b ≠ a ∧ (x-b)/(b-a) ∈ Ioo (-(1/3)) 1 ∧
        ∀ r : ℝ, |x-a| ^ r = |b-a| ^ r * (1+(x-b)/(b-a)) ^ r := by
  by_cases h : |x-a| ≤ 2*|x-b|
  · left
    rw [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hx))]
    exact h
  right
  have h : 2*|x-b| < |x-a| := lt_of_not_ge h
  have he : b ≠ a := by intro e; rw [← e] at h; linarith [abs_nonneg (x-b)]
  let q := (x-b)/(b-a)
  have ht : x-b = (b-a)*q := (mul_div_cancel₀ _ (sub_ne_zero.mpr he)).symm
  have hu : x-a = (b-a)*(1+q) := by rw [mul_add,mul_one,← ht]; ring
  rw [ht,hu,abs_mul,abs_mul] at h
  have hs : 2*|q| < |1+q| :=
    lt_of_mul_lt_mul_left (show |b-a| * (2*|q|) < |b-a| * |1+q| by linarith) (abs_nonneg _)
  have hp : 0 < 1+q := by
    by_contra! hn
    rw [abs_of_nonpos hn] at hs
    linarith [neg_le_abs q]
  rw [abs_of_pos hp] at hs
  have hm : q ∈ Ioo (-(1/3)) 1 := ⟨by linarith [neg_le_abs q],by linarith [le_abs_self q]⟩
  refine ⟨he,hm,fun r => ?_⟩
  rw [hu,abs_mul,abs_of_pos hp,Real.mul_rpow (abs_nonneg _) hp.le]

def profile {ι : Type} (r b : ι → ℝ) (τ : ℝ) := fun i => b i * τ ^ r i

theorem rebase {ι : Type} (r b : ι → ℝ) {τ e : ℝ} (hτ : 0 < τ) (he : 0 < 1+e) :
    profile r b (τ*(1+e)) = profile r (profile r b τ) (1+e) := by
  funext i
  simp only [profile,Real.mul_rpow hτ.le he.le,mul_assoc]

theorem clock_weight {τ e : ℝ} (hτ : 0 < τ) (he : 0 < 1+e) (r c : ℝ) :
    (e/(1+e))*c*(τ*(1+e))^r = c*τ^(r-1)*(τ*e)*(1+e)^(r-1) := by
  rw [Real.mul_rpow hτ.le he.le,Real.rpow_sub_one hτ.ne',Real.rpow_sub_one he.ne']
  field_simp

theorem baseline_analytic {ι : Type} [Fintype ι] (r : ι → ℝ) (z : (ι → ℝ) × ℝ) (h : 0 < 1+z.2) :
    AnalyticAt ℝ (fun w => profile r w.1 (1+w.2)) z := by
  have he : AnalyticAt ℝ (fun w : (ι → ℝ) × ℝ => 1+w.2) z := analyticAt_const.add analyticAt_snd
  exact analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp analyticAt_fst i).mul
    ((analytic_power (r i) h).comp_of_eq he rfl)

theorem relative_bins {K : Set ℝ} (hK : IsCompact K) (hp : K ⊆ Ioi 0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ S : Finset ℝ, ∀ t ∈ K, ∃ a ∈ S, 0 < a ∧ a < t ∧ t < a*(1+θ) := by
  let U := fun a => Ioo a (a*(1+θ))
  have he : K ⊆ ⋃ a, U a := by
    intro t ht
    have ht : 0 < t := hp ht
    obtain ⟨a,h₁,h₂⟩ := exists_between (div_lt_self ht (by linarith : 1 < 1+θ))
    exact mem_iUnion_of_mem a ⟨h₂,(div_lt_iff₀ (by linarith)).mp h₁⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U (fun _ => isOpen_Ioo) he
  refine ⟨S,fun t ht => ?_⟩
  obtain ⟨a,ha,h₁,h₂⟩ := mem_iUnion₂.mp (hS ht)
  exact ⟨a,ha,pos_of_mul_pos_left ((show 0 < t from hp ht).trans h₂) (by linarith),h₁,h₂⟩

end Hilbert16.Interior.Euler

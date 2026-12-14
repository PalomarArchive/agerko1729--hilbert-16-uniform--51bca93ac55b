module

public import Hilbert16.Dbar
public import Hilbert16.Maximum.Two
public import Hilbert16.Maximum.Envelope

@[expose] public section

/-!
# The weighted setting of Hypothesis 6.5

The cost on a defect support is c_* U_k / 2. Half of the cost
absorbs the holomorphic weight. The other half controls an
integrable envelope. We normalize the weight by exp(-m), where
m is any common upper bound for 0, Hℓ and K_H.
-/

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology

namespace Hilbert16.Maximum
open CauchyGreen

structure Setting where
  Ω : Set ℂ
  b : ℝ
  w : ℝ
  ψ : ℂ → ℂ
  L : ℂ → ℂ
  Z : ℂ → ℂ
  G : ℂ → ℂ
  geom : Geometry Ω ψ
  isOpen : IsOpen Ω
  w_nonneg : 0 ≤ w
  strip : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w/2
  hL : DiffContOnCl ℂ L Ω
  hZ : DiffContOnCl ℂ Z Ω
  hG : ContDiffOn ℝ 1 G Ω
  cont : ContinuousOn G (closure Ω)
  lowerZ : ∀ z ∈ closure Ω, -1 ≤ (Z z).re
  upperL : ∀ z ∈ Ω, (L z).re ≤ 2 * Real.exp (ψ z).re
  sides : ∀ z ∈ frontier Ω, (L z).re = 0 ∨ z.re = b
  Cg : ℝ
  Bg : ℝ
  Bfront : ℝ
  Cg_nonneg : 0 ≤ Cg
  growth : ∀ z ∈ Ω, ‖G z‖ ≤ Real.exp (Cg * Real.exp (ψ z).re + Bg)
  boundary : ∀ z ∈ frontier Ω, ‖G z‖ ≤ Real.exp (Cg * (Z z).re + Bfront)
  q : ℕ
  support : Fin q → Set ℂ
  cost : Fin q → ℂ → ℝ
  M : ℝ
  M_nonneg : 0 ≤ M
  defect : ∀ z ∈ Ω, ‖dbar G z‖ ≤
    ∑ i, (support i).indicator (fun v => Real.exp (-2 * cost i v)) z
  half_cost : ∀ i z, z ∈ Ω → z ∈ support i → Real.exp (-cost i z) ≤ M * Real.exp (-z.re)
  cost_nonneg : ∀ i z, z ∈ Ω → z ∈ support i → 0 ≤ cost i z
  grows : ∀ i (H : ℝ), 0 < H → ∃ R : ℝ, ∀ z ∈ Ω, z ∈ support i → R ≤ z.re →
    H * (L z).re ≤ cost i z

namespace Setting
variable (S : Setting)

/-- The set whose supremum is max(0,Hℓ,K_H) in (6.3). -/
def charges (H : ℝ) : Set ℝ :=
  {0} ∪ (fun z => H * (S.L z).re) '' frontier S.Ω ∪
    ⋃ i, (fun z => H * (S.L z).re - S.cost i z) '' (S.Ω ∩ S.support i)

private theorem bounded_left (H R : ℝ) :
    ∃ c : ℝ, ∀ z ∈ closure S.Ω, z.re < R → H * (S.L z).re ≤ c := by
  let T := S.Ω ∩ re ⁻¹' Iio R
  have hc : IsCompact (closure T) := (S.geom.bounded R).isCompact_closure
  have hsub : closure T ⊆ closure S.Ω := closure_mono inter_subset_left
  have hL : ContinuousOn (fun z => H * (S.L z).re) (closure T) :=
    continuousOn_const.mul (continuous_re.comp_continuousOn (S.hL.continuousOn.mono hsub))
  obtain ⟨c,hc'⟩ := hc.bddAbove_image hL
  refine ⟨c,fun z hz hr => hc' ⟨z,?_,rfl⟩⟩
  rw [mem_closure_iff_nhds]
  intro V hv
  have hu : re ⁻¹' Iio R ∈ 𝓝 z := (isOpen_Iio.preimage continuous_re).mem_nhds hr
  obtain ⟨y,⟨h₁,h₂⟩,h₃⟩ := mem_closure_iff_nhds.mp hz _ (inter_mem hv hu)
  exact ⟨y,h₁,h₃,h₂⟩

theorem bddAbove_charges (H : ℝ) (hH : 0 < H) : BddAbove (S.charges H) := by
  choose R hR using (fun i => S.grows i H hH)
  obtain ⟨r,hr⟩ := (finite_range R).bddAbove
  obtain ⟨c,hc⟩ := S.bounded_left H (max S.b r + 1)
  refine ⟨max 0 c,?_⟩
  rintro _ ((h | ⟨z,hz,rfl⟩) | h)
  · subst_vars
    exact le_max_left _ _
  · rcases S.sides z hz with h | h
    · simp [h]
    · exact (hc z (frontier_subset_closure hz) (by rw [h]; linarith [le_max_left S.b r])).trans
        (le_max_right _ _)
  · obtain ⟨i,z,⟨hz,hj⟩,rfl⟩ := mem_iUnion.mp h
    rcases le_or_gt (R i) z.re with hu | hu
    · exact (sub_nonpos.mpr (hR i z hz hj hu)).trans (le_max_left _ _)
    · have h₀ : R i ≤ r := hr (mem_range_self i)
      have h₁ := hc z (subset_closure hz) (by linarith [le_max_right S.b r])
      exact ((sub_le_self _ (S.cost_nonneg i z hz hj)).trans h₁).trans (le_max_right _ _)

def weight (C H m : ℝ) (z : ℂ) : ℂ := exp (H * S.L z - C * S.Z z - m)

theorem norm_weight (C H m : ℝ) (z : ℂ) :
    ‖S.weight C H m z‖ = Real.exp (H * (S.L z).re - C * (S.Z z).re - m) := by
  simp [weight, norm_exp, mul_re]

theorem hol_weight (C H m : ℝ) : DiffContOnCl ℂ (S.weight C H m) S.Ω :=
  ⟨(((S.hL.differentiableOn.const_mul _).sub
    (S.hZ.differentiableOn.const_mul _)).sub_const _).cexp,
    (((continuousOn_const.mul S.hL.continuousOn).sub
      (continuousOn_const.mul S.hZ.continuousOn)).sub continuousOn_const).cexp⟩

def weighted (C H m : ℝ) (z : ℂ) : ℂ := S.weight C H m z * S.G z

theorem diff_weighted (C H m : ℝ) : ContDiffOn ℝ 1 (S.weighted C H m) S.Ω := by
  have hw : AnalyticOnNhd ℝ (S.weight C H m) S.Ω := fun z hz =>
    ((S.hol_weight C H m).differentiableOn.analyticAt (S.isOpen.mem_nhds hz)).restrictScalars
  exact (hw.contDiffOn S.isOpen.uniqueDiffOn).mul S.hG

theorem dbar_weighted (C H m : ℝ) {z : ℂ} (hz : z ∈ S.Ω) :
    dbar (S.weighted C H m) z = S.weight C H m z * dbar S.G z := by
  have h := ((S.hol_weight C H m).differentiableOn z hz).differentiableAt (S.isOpen.mem_nhds hz)
  have h' := ((S.hG.differentiableOn one_ne_zero) z hz).differentiableAt (S.isOpen.mem_nhds hz)
  unfold weighted
  rw [dbar_mul (h.restrictScalars ℝ) h', dbar_eq_zero h, mul_zero, add_zero]

def mass (C : ℝ) : ℝ := Real.exp C * S.q * S.M

theorem mass_nonneg (C : ℝ) : 0 ≤ S.mass C :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) S.M_nonneg

variable {C H m : ℝ}

theorem weighted_defect (hC : 0 ≤ C) (hm : m ∈ upperBounds (S.charges H)) {z : ℂ} (hz : z ∈ S.Ω) :
    ‖dbar (S.weighted C H m) z‖ ≤ S.mass C * Real.exp (-z.re) := by
  rw [S.dbar_weighted _ _ _ hz, norm_mul]
  apply (mul_le_mul_of_nonneg_left (S.defect z hz) (norm_nonneg _)).trans
  rw [Finset.mul_sum]
  have hi (i : Fin S.q) :
      ‖S.weight C H m z‖ * (S.support i).indicator (fun v => Real.exp (-2 * S.cost i v)) z ≤
        Real.exp C * (S.M * Real.exp (-z.re)) := by
    by_cases hj : z ∈ S.support i
    · rw [indicator_of_mem hj, S.norm_weight, ← Real.exp_add]
      have h₀ : H * (S.L z).re - S.cost i z ≤ m :=
        hm (Or.inr (mem_iUnion_of_mem i ⟨z,⟨hz,hj⟩,rfl⟩))
      have he := mul_le_mul_of_nonneg_left (S.lowerZ z (subset_closure hz)) hC
      calc
        _ ≤ Real.exp (C + -S.cost i z) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ _ := by
          rw [Real.exp_add]
          exact mul_le_mul_of_nonneg_left (S.half_cost i z hz hj) (Real.exp_pos _).le
    · rw [indicator_of_notMem hj, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg S.M_nonneg (Real.exp_pos _).le)
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans_eq ?_
  simp [mass, mul_assoc, mul_left_comm, mul_comm]

theorem weighted_boundary (hC : S.Cg ≤ C) (hm : m ∈ upperBounds (S.charges H))
    {z : ℂ} (hz : z ∈ frontier S.Ω) : ‖S.weighted C H m z‖ ≤ Real.exp (S.Bfront + C) := by
  have h₀ : H * (S.L z).re ≤ m := hm (Or.inl (Or.inr ⟨z,hz,rfl⟩))
  have he := mul_le_mul_of_nonneg_left (S.lowerZ z (frontier_subset_closure hz)) (sub_nonneg.mpr hC)
  unfold weighted
  rw [norm_mul, S.norm_weight]
  refine (mul_le_mul_of_nonneg_left (S.boundary z hz) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [S.Cg_nonneg]

theorem weighted_growth (hC : 0 ≤ C) (hH : 0 ≤ H) (hm : m ∈ upperBounds (S.charges H))
    {z : ℂ} (hz : z ∈ S.Ω) : ‖S.weighted C H m z‖ ≤
      Real.exp ((2*H+S.Cg) * Real.exp (S.ψ z).re + (C+S.Bg)) := by
  have h₀ : 0 ≤ m := hm (Or.inl (Or.inl rfl))
  have hl := mul_le_mul_of_nonneg_left (S.upperL z hz) hH
  have he := mul_le_mul_of_nonneg_left (S.lowerZ z (subset_closure hz)) hC
  unfold weighted
  rw [norm_mul, S.norm_weight]
  refine (mul_le_mul_of_nonneg_left (S.growth z hz) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

end Setting
end Hilbert16.Maximum

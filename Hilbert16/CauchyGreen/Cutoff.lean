module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-! A smooth cutoff inside the outer domain (§5.25, Step 3). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Metric
open Real (smoothTransition)

/-- In the strip construction the arguments are the rescaled outer side coordinate
and the distance to the left boundary, with affine rescaling to the unit interval. -/
def cutoff (Ω : Set ℂ) (g h : ℂ → ℝ) : ℂ → ℝ :=
  Ω.indicator fun z => smoothTransition (g z) * smoothTransition (h z)

variable {Ω : Set ℂ} {g h : ℂ → ℝ} {z : ℂ}

lemma cutoff_eq (hz : z ∈ Ω) :
    cutoff Ω g h z = smoothTransition (g z) * smoothTransition (h z) := indicator_of_mem hz _

lemma cutoff_eq_one (hz : z ∈ Ω) (hg : 1 ≤ g z) (hh : 1 ≤ h z) : cutoff Ω g h z = 1 := by
  rw [cutoff_eq hz, smoothTransition.one_of_one_le hg, smoothTransition.one_of_one_le hh, one_mul]

lemma cutoff_conj (ho : ∀ z ∈ Ω, conjCLE z ∈ Ω) (hg : ∀ z ∈ Ω, g (conjCLE z) = g z)
    (hh : ∀ z ∈ Ω, h (conjCLE z) = h z) (z : ℂ) : cutoff Ω g h (conjCLE z) = cutoff Ω g h z := by
  by_cases hz : z ∈ Ω
  · rw [cutoff_eq hz, cutoff_eq (ho z hz), hg z hz, hh z hz]
  have h' : conjCLE z ∉ Ω := fun h => hz (by simpa using ho _ h)
  rw [cutoff, indicator_of_notMem h', indicator_of_notMem hz]

lemma cutoff_support (ho : IsOpen Ω) (hg : ContinuousOn g (closure Ω))
    (hh : ContinuousOn h (closure Ω)) (hb : ∀ z ∈ frontier Ω, g z < 0 ∨ h z < 0) :
    tsupport (cutoff Ω g h) ⊆ Ω := by
  have hs : tsupport (cutoff Ω g h) ⊆
      (closure Ω ∩ g ⁻¹' Ici 0) ∩ (closure Ω ∩ h ⁻¹' Ici 0) := by
    refine closure_minimal ?_ ((hg.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici).inter
      (hh.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici))
    intro z hz
    change cutoff Ω g h z ≠ 0 at hz
    have hΩ : z ∈ Ω := by
      by_contra hn
      exact hz (indicator_of_notMem hn _)
    rw [cutoff_eq hΩ, mul_ne_zero_iff] at hz
    have hg' := lt_of_not_ge (mt smoothTransition.zero_of_nonpos hz.1)
    have hh' := lt_of_not_ge (mt smoothTransition.zero_of_nonpos hz.2)
    exact ⟨⟨subset_closure hΩ, hg'.le⟩, subset_closure hΩ, hh'.le⟩
  intro z hz
  obtain ⟨⟨hΩ, hg'⟩, _, hh'⟩ := hs hz
  by_contra hn
  rcases hb z (ho.frontier_eq.symm ▸ ⟨hΩ, hn⟩) with h | h
  · exact h.not_ge hg'
  · exact h.not_ge hh'

lemma cutoff_smooth {n : ℕ∞} (ho : IsOpen Ω) (hg : ContDiffOn ℝ n g Ω)
    (hh : ContDiffOn ℝ n h Ω) (hs : tsupport (cutoff Ω g h) ⊆ Ω) :
    ContDiff ℝ n (cutoff Ω g h) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ Ω
  · apply ((smoothTransition.contDiff.comp_contDiffOn hg).mul
      (smoothTransition.contDiff.comp_contDiffOn hh)).contDiffAt (ho.mem_nhds hz) |>.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with w hw using cutoff_eq hw
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (mt (hs ·) hz))

private lemma transition_bound (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, ∀ i ≤ n, ‖iteratedFDeriv ℝ i smoothTransition t‖ ≤ B := by
  let M := fun t => ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i smoothTransition t‖
  have hc : Continuous M := by
    apply continuous_finsetSum
    intro i _
    exact (smoothTransition.contDiff (n := i)).continuous_iteratedFDeriv'.norm
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  refine ⟨max 1 B, le_max_left _ _, fun t i hi => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · refine le_trans ?_ ((hB (mem_image_of_mem M ht)).trans (le_max_right _ _))
    exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j smoothTransition t‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  rcases eq_or_ne i 0 with rfl | hi'
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (smoothTransition.nonneg _)]
    exact (smoothTransition.le_one _).trans (le_max_left _ _)
  obtain ⟨c, he⟩ : ∃ c, smoothTransition =ᶠ[𝓝 t] fun _ => c := by
    rcases not_and_or.mp ht with h | h
    · refine ⟨0, ?_⟩
      filter_upwards [eventually_lt_nhds (lt_of_not_ge h)] with w hw using
        smoothTransition.zero_of_nonpos hw.le
    · refine ⟨1, ?_⟩
      filter_upwards [eventually_gt_nhds (lt_of_not_ge h)] with w hw using
        smoothTransition.one_of_one_le hw.le
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi']
  simp

lemma jet_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    {A B : ℝ} {n j : ℕ} (ho : IsOpen Ω) (hz : z ∈ Ω)
    (hg : ContDiffOn ℝ n g Ω) (hf : ContDiffOn ℝ n f Ω) (hj : j ≤ n)
    (ha : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g z‖ ≤ A)
    (hb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun x => g x • f x) z‖ ≤ (2 : ℝ) ^ j * A * B := by
  have hA := (norm_nonneg _).trans (ha j le_rfl)
  have he := norm_iteratedFDerivWithin_smul_le hg hf ho.uniqueDiffOn hz (n := j) (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j ho hz] at he
  refine he.trans ?_
  have hh : (2 : ℝ) ^ j = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose j).symm
  rw [hh, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_of_isOpen i ho hz, iteratedFDerivWithin_of_isOpen (j - i) ho hz]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i h) (by positivity))
    (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)

private lemma transition_comp_bound {n : ℕ} (ho : IsOpen Ω) (hz : z ∈ Ω)
    (hg : ContDiffOn ℝ n g Ω) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g z‖ ≤ A)
    (hb : ∀ t, ∀ i ≤ n, ‖iteratedFDeriv ℝ i smoothTransition t‖ ≤ B)
    (j : ℕ) (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (smoothTransition ∘ g) z‖ ≤ (n.factorial : ℝ) * B * A ^ n := by
  rw [← iteratedFDerivWithin_of_isOpen j ho hz]
  calc
    _ ≤ (j.factorial : ℝ) * B * A ^ j := by
      refine norm_iteratedFDerivWithin_comp_le smoothTransition.contDiff.contDiffOn hg
        (by exact_mod_cast hj) uniqueDiffOn_univ ho.uniqueDiffOn (mapsTo_univ _ _) hz ?_ ?_
      · intro i hi
        rw [iteratedFDerivWithin_univ]
        exact hb _ i (hi.trans hj)
      · intro i hi hi'
        rw [iteratedFDerivWithin_of_isOpen i ho hz]
        exact (h i hi (hi'.trans hj)).trans (le_self_pow₀ hA (by omega))
    _ ≤ _ := by gcongr

/-- The transition costs a fixed polynomial in the derivatives of its arguments. -/
theorem cutoff_derivatives (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Set ℂ} {g h : ℂ → ℝ} {z : ℂ} {A : ℝ}, IsOpen Ω → z ∈ Ω →
      ContDiffOn ℝ n g Ω → ContDiffOn ℝ n h Ω → 1 ≤ A →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g z‖ ≤ A) →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i h z‖ ≤ A) →
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i (cutoff Ω g h) z‖ ≤ C * A ^ (2 * n) := by
  obtain ⟨B, hB, hb⟩ := transition_bound n
  refine ⟨2 ^ n * ((n.factorial : ℝ) * B) ^ 2, by positivity, ?_⟩
  intro Ω g h z A ho hz hg hh hA h₁ h₂ i hi
  have he : cutoff Ω g h =ᶠ[𝓝 z] fun x => smoothTransition (g x) • smoothTransition (h x) := by
    filter_upwards [ho.mem_nhds hz] with x hx using cutoff_eq hx
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
  refine (jet_smul_real ho hz (smoothTransition.contDiff.comp_contDiffOn hg)
    (smoothTransition.contDiff.comp_contDiffOn hh) hi
    (fun j hj => transition_comp_bound ho hz hg hA hB h₁ hb j (hj.trans hi))
    (fun j hj => transition_comp_bound ho hz hh hA hB h₂ hb j (hj.trans hi))).trans ?_
  rw [two_mul, pow_add]
  calc
    _ ≤ 2 ^ n * ((n.factorial : ℝ) * B * A ^ n) * ((n.factorial : ℝ) * B * A ^ n) := by
      gcongr
      norm_num
    _ = _ := by ring

end Hilbert16.CauchyGreen

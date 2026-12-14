module

public import Hilbert16.CauchyGreen.Side

@[expose] public section

/-! Topology of a symmetric domain between two graphs. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Metric

def tube (b : ℝ) (v : ℝ → ℝ) := {z : ℂ | b < z.re ∧ |z.im| < v z.re}
def closedTube (b : ℝ) (v : ℝ → ℝ) := {z : ℂ | b ≤ z.re ∧ |z.im| ≤ v z.re}

variable {b : ℝ} {v : ℝ → ℝ}

lemma tube_isOpen (hv : Continuous v) : IsOpen (tube b v) :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_im.abs (hv.comp continuous_re))

lemma closedTube_isClosed (hv : Continuous v) : IsClosed (closedTube b v) :=
  (isClosed_le continuous_const continuous_re).inter
    (isClosed_le continuous_im.abs (hv.comp continuous_re))

private def stretch (v : ℝ → ℝ) (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2 * v p.1⟩

private lemma continuous_stretch (hv : Continuous v) : Continuous (stretch v) := by
  unfold stretch
  simp_rw [mk_eq_add_mul_I]
  fun_prop

private lemma tube_image (hp : ∀ u, b ≤ u → 0 < v u) :
    tube b v = stretch v '' (Ioi b ×ˢ Ioo (-1) 1) := by
  ext z
  constructor
  · rintro ⟨hu, ht⟩
    have h := hp z.re hu.le
    refine ⟨(z.re, z.im / v z.re), ⟨hu, ?_⟩, ?_⟩
    · change -1 < z.im / v z.re ∧ z.im / v z.re < 1
      rwa [← abs_lt, abs_div, abs_of_pos h, div_lt_one h]
    · simp [stretch, h.ne']
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    have h := hp u (le_of_lt hu)
    refine ⟨hu, ?_⟩
    change |t * v u| < v u
    rw [abs_mul, abs_of_pos h]
    exact mul_lt_of_lt_one_left h (abs_lt.mpr ht)

lemma tube_isConnected (hv : Continuous v) (hp : ∀ u, b ≤ u → 0 < v u) :
    IsConnected (tube b v) := by
  rw [tube_image hp]
  exact (isConnected_Ioi.prod (isConnected_Ioo (by norm_num))).image _ (continuous_stretch hv).continuousOn

lemma closure_tube (hv : Continuous v) (hp : ∀ u, b ≤ u → 0 < v u) :
    closure (tube b v) = closedTube b v := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩) (closedTube_isClosed hv)
  rw [tube_image hp]
  refine Subset.trans ?_ (image_closure_subset_closure_image (continuous_stretch hv))
  rw [closure_prod_eq, closure_Ioi, closure_Ioo (by norm_num)]
  rintro z ⟨hu, ht⟩
  have h := hp z.re hu
  refine ⟨(z.re, z.im / v z.re), ⟨hu, ?_⟩, ?_⟩
  · change -1 ≤ z.im / v z.re ∧ z.im / v z.re ≤ 1
    rwa [← abs_le, abs_div, abs_of_pos h, div_le_one h]
  · simp [stretch, h.ne']

lemma frontier_tube (hv : Continuous v) (hp : ∀ u, b ≤ u → 0 < v u) :
    frontier (tube b v) = {z ∈ closedTube b v | z.re = b ∨ |z.im| = v z.re} := by
  rw [(tube_isOpen hv).frontier_eq, closure_tube hv hp]
  ext z
  simp only [Set.mem_sdiff, mem_ofPred_eq, tube, closedTube]
  grind

/-- A graph determined by a strict sign change is continuous, even when the estimates
that locate it have no regularity in the horizontal variable. -/
lemma continuous_side {Ω : Set ℂ} {G : ℂ → ℂ} (ho : IsOpen Ω) (hc : ContinuousOn G Ω)
    (hp : ∀ u, b ≤ u → 0 < v u) (hm : ∀ u, b ≤ u → (⟨u, v u⟩ : ℂ) ∈ Ω)
    (hs : ∀ u, b ≤ u → ∀ t, 0 ≤ t → (⟨u, t⟩ : ℂ) ∈ Ω →
      (0 < vertical G u t ↔ t < v u) ∧ (vertical G u t < 0 ↔ v u < t)) :
    ContinuousOn v (Ici b) := by
  intro u hu
  have hvt : Continuous (fun t : ℝ => (⟨u, t⟩ : ℂ)) := by simp_rw [mk_eq_add_mul_I]; fun_prop
  have hzt (t : ℝ) : Continuous (fun x : ℝ => (⟨x, t⟩ : ℂ)) := by simp_rw [mk_eq_add_mul_I]; fun_prop
  have hne (t : ℝ) (ht : (⟨u, t⟩ : ℂ) ∈ Ω) : ∀ᶠ x in 𝓝 u, (⟨x, t⟩ : ℂ) ∈ Ω :=
    (hzt t).continuousAt (ho.mem_nhds ht)
  have hct (t : ℝ) (ht : (⟨u, t⟩ : ℂ) ∈ Ω) : ContinuousAt (fun x => vertical G x t) u :=
    continuous_re.continuousAt.comp ((hc.continuousAt (ho.mem_nhds ht)).comp
      (f := fun x : ℝ => (⟨x, t⟩ : ℂ)) (hzt t).continuousAt)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (hvt.continuousAt (ho.mem_nhds (hm u hu)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min (lt_min hε hr) (hp u hu))
  obtain ⟨⟨haε, har⟩, hav⟩ := (lt_min_iff.mp ha').imp_left lt_min_iff.mp
  let l := v u - a
  let k := v u + a
  have hl : 0 ≤ l := by unfold l; linarith
  have hk : 0 ≤ k := by unfold k; linarith
  have hL : (⟨u, l⟩ : ℂ) ∈ Ω := hr' (show dist l (v u) < r by simpa [l, Real.dist_eq, abs_of_pos ha])
  have hR : (⟨u, k⟩ : ℂ) ∈ Ω := hr' (show dist k (v u) < r by simpa [k, Real.dist_eq, abs_of_pos ha])
  have hl' := (hs u hu l hl hL).1.mpr (sub_lt_self _ ha)
  have hk' := (hs u hu k hk hR).2.mpr (lt_add_of_pos_right _ ha)
  have h : ∀ᶠ x in 𝓝 u, b ≤ x → dist (v x) (v u) < ε := by
    filter_upwards [hne l hL, hne k hR, continuousAt_const.eventually_lt (hct l hL) hl',
      (hct k hR).eventually_lt continuousAt_const hk'] with x hL' hR' h₁ h₂ hx
    have hh₁ := (hs x hx l hl hL').1.mp h₁
    have hh₂ := (hs x hx k hk hR').2.mp h₂
    rw [Real.dist_eq, abs_lt]
    dsimp only [l, k] at hh₁ hh₂
    constructor <;> linarith
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx' using hx hx'

end Hilbert16.CauchyGreen

module

public import Hilbert16.Interior.Euler

@[expose] public section

/-!
# Finite relative bins independent of parameter magnitudes (§12.8)

On every bin the new varying argument is small. Its baseline
depends only on the monomial coefficient, weight and bin label.
The displacement of the whole argument tuple can be prescribed
in advance, uniformly on a compact physical image.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Euler

variable {ι : Type} [Fintype ι]

def baseline (r b : ι → ℝ) (i : ι) (a : ℝ) := a / |b i| ^ (r i)⁻¹

theorem scalar_bins (r : ℝ) {M δ θ : ℝ} (hd : 0 < δ) (ht : 0 < θ) :
    ∃ S : Finset ℝ, ∀ b τ : ℝ, r ≠ 0 → 0 < τ → δ ≤ |b*τ^r| → |b*τ^r| ≤ M →
      ∃ a ∈ S, let t := a / |b| ^ r⁻¹
        0 < t ∧ ∃ e ∈ Ioo 0 θ, τ = t*(1+e) := by
  let f := fun y : ℝ => y ^ r⁻¹
  let K := f '' Icc δ M
  have hk : IsCompact K := isCompact_Icc.image_of_continuousOn (fun y hy =>
    (analytic_power r⁻¹ (hd.trans_le hy.1)).continuousAt.continuousWithinAt)
  have hp : K ⊆ Ioi 0 := by
    rintro _ ⟨y,hy,rfl⟩
    exact Real.rpow_pos_of_pos (hd.trans_le hy.1) _
  obtain ⟨S,hs⟩ := relative_bins hk hp ht
  refine ⟨S,fun b τ hr hτ h₁ h₂ => ?_⟩
  let v := |b| ^ r⁻¹
  have hb : b ≠ 0 := by intro hb; simp [hb] at h₁; linarith
  have hv : 0 < v := Real.rpow_pos_of_pos (abs_pos.mpr hb) _
  have hk' : v*τ ∈ K := by
    refine ⟨|b*τ^r|,⟨h₁,h₂⟩,?_⟩
    unfold f
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hτ r),Real.mul_rpow (abs_nonneg _) (by positivity),
      ← Real.rpow_mul hτ.le,mul_inv_cancel₀ hr,Real.rpow_one]
  obtain ⟨a,ha,ha',hu,hl⟩ := hs _ hk'
  have he₁ : 1 < v*τ/a := (lt_div_iff₀ ha').mpr (by simpa using hu)
  have he₂ : v*τ/a < 1+θ := (div_lt_iff₀ ha').mpr (by simpa only [mul_comm a] using hl)
  refine ⟨a,ha,div_pos ha' hv,v*τ/a-1,⟨by linarith,by linarith⟩,?_⟩
  change τ = a/v*(1+(v*τ/a-1))
  field_simp
  ring

theorem baseline_close (r : ι → ℝ) {K : Set (ι → ℝ)} (hk : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ θ > 0, ∀ (b : ι → ℝ) (τ e : ℝ), 0 < τ → e ∈ Ioo 0 θ → profile r b (τ*(1+e)) ∈ K →
      dist (profile r b τ) (profile r b (τ*(1+e))) < ε := by
  have ht : ∀ᶠ e in 𝓝 (0:ℝ), ∀ x ∈ K, dist (profile (-r) x (1+e)) x < ε := by
    apply hk.eventually_forall_of_forall_eventually
    intro x _
    have hf := (baseline_analytic (-r) (x,0) (by norm_num)).continuousAt
    have hu : ContinuousAt (fun z : ℝ × (ι → ℝ) => profile (-r) z.2 (1+z.1)) (0,x) :=
      hf.comp_of_eq (continuousAt_snd.prodMk continuousAt_fst) rfl
    apply (hu.dist continuousAt_snd).eventually_lt continuousAt_const
    have h₁ : profile (-r) x 1 = x := by funext i; simp [profile]
    simpa [h₁] using he
  obtain ⟨θ,hθ,h⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨θ,hθ,fun b τ e hτ he hk => ?_⟩
  have hp : 0 < 1+e := by linarith [he.1]
  have ht' := h (show dist e 0 < θ by simpa [abs_of_pos he.1] using he.2) _ hk
  have hh : profile (-r) (profile r b (τ*(1+e))) (1+e) = profile r b τ := by
    funext i
    simp [profile,Real.mul_rpow hτ.le hp.le,Real.rpow_neg hp.le,mul_assoc,
      (Real.rpow_pos_of_pos hp (r i)).ne']
  rwa [hh] at ht'

theorem finite_bins (r : ι → ℝ) {K : Set (ι → ℝ)} (hk : IsCompact K) {δ ε : ℝ}
    (hd : 0 < δ) (he : 0 < ε) :
    ∃ S : ι → Finset ℝ, ∀ b τ, 0 < τ → profile r b τ ∈ K →
      (∀ i, r i ≠ 0 → |profile r b τ i| < δ) ∨
        ∃ i, r i ≠ 0 ∧ b i ≠ 0 ∧ ∃ a ∈ S i, let t := baseline r b i a
          0 < t ∧ ∃ e ∈ Ioo 0 δ, τ = t*(1+e) ∧ dist (profile r b t) (profile r b τ) < ε := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨θ,hθ,h⟩ := baseline_close r hk he
  choose S hS using fun i => scalar_bins (M := M) (r i) hd (lt_min hθ hd)
  refine ⟨S,fun b τ hτ hk => ?_⟩
  by_cases hi : ∀ i, r i ≠ 0 → |profile r b τ i| < δ
  · exact Or.inl hi
  push Not at hi
  obtain ⟨i,hi,hb⟩ := hi
  have hb' : b i ≠ 0 := by intro hh; simp [profile,hh] at hb; linarith
  have hm : |profile r b τ i| ≤ M := (norm_le_pi_norm (profile r b τ) i).trans (hM _ hk)
  obtain ⟨a,ha,hp,e,he,hτ'⟩ := hS i (b i) τ hi hτ hb hm
  refine Or.inr ⟨i,hi,hb',a,ha,hp,e,⟨he.1,lt_of_lt_of_le he.2 (min_le_right ..)⟩,hτ',?_⟩
  rw [hτ'] at hk ⊢
  exact h _ _ _ hp ⟨he.1,lt_of_lt_of_le he.2 (min_le_left ..)⟩ hk

end Hilbert16.Interior.Euler

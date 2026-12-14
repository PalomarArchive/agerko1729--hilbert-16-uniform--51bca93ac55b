module

public import Hilbert16.Flags.BoundedRead
public import Hilbert16.Elimination.Monomial
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section

/-!
# Analytic substitution and regular implicit solutions

The arguments in the implicit equation may be bounded signed
expressions. Their normalized analytic representation permits
substitution and gives an actual locally unique root.
-/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Elimination.Scales
variable {B : Box} {n : ℕ} {D : Scales B n}
  {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace AnalyticRead
variable {f : B.X × B.Y → E}

theorem nearby_limit (hf : D.AnalyticRead f) (hD : D.Analytic) {c : E}
    (ht : Tendsto (f ∘ B.atHit) atTop (𝓝 c)) : Tendsto f B.nearby (𝓝 c) := by
  obtain ⟨v,hv⟩ := hf.limit hD
  exact tendsto_nhds_unique ((hv.mono_left B.ranges_le_nearby).comp B.hits) ht ▸ hv

theorem pi {I : Type*} [Fintype I] {f : I → B.X × B.Y → E}
    (h : ∀ i, D.AnalyticRead (f i)) : D.AnalyticRead (fun q i => f i q) := by
  let L := fun i => ContinuousLinearMap.single ℝ (fun _ : I => E) i
  refine (sum Finset.univ (fun i _ => (h i).map (L i).analyticAt)).congr (.of_forall fun q => ?_)
  rw [Finset.sum_apply]
  exact Finset.univ_sum_single (fun i => f i q)

theorem solve [CompleteSpace E] [CompleteSpace X] (hf : D.AnalyticRead f) (hD : D.Analytic)
    {p : E} {x : X} (ht : Tendsto (f ∘ B.atHit) atTop (𝓝 p))
    {F : E × X → X} (ha : AnalyticAt ℝ F (p,x)) (hz : F (p,x) = 0)
    (hi : (fderiv ℝ (fun u => F (p,u)) x).IsInvertible) :
    ∃ u : B.X × B.Y → X, D.AnalyticRead u ∧ Tendsto u B.nearby (𝓝 x) ∧
      (∀ᶠ q in B.nearby, F (f q,u q) = 0) ∧
      (∀ᶠ q in B.nearby ×ˢ 𝓝 x, F (f q.1,q.2) = 0 ↔ u q.1 = q.2) := by
  have hd : (fderiv ℝ F (p,x) ∘L ContinuousLinearMap.inr ℝ E X).IsInvertible := by
    rw [← (ha.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p _)).fderiv]
    exact hi
  have hc : ContDiffAt ℝ ⊤ F (p,x) := ha.contDiffAt
  let g := hc.implicitFunction top_ne_bot hd
  have hg : AnalyticAt ℝ g p := (hc.contDiffAt_implicitFunction top_ne_bot hd).analyticAt
  have he : g p = x := hc.implicitFunction_apply_self top_ne_bot hd
  have hv := hf.nearby_limit hD ht
  refine ⟨g ∘ f,hf.comp hD (hv.mono_left B.ranges_le_nearby) hg,he ▸ hg.continuousAt.tendsto.comp hv,?_,?_⟩
  · have hh := hc.eventually_apply_implicitFunction top_ne_bot hd
    rw [hz] at hh
    exact hv.eventually hh
  have hh := hc.eventually_apply_eq_iff_implicitFunction top_ne_bot hd
  rw [hz] at hh
  exact ((hv.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually hh

end AnalyticRead

theorem Regular.substitute {I : Type*} [Fintype I] (hD : D.Analytic)
    {f : I → B.Scalar} (hf : ∀ i, D.Regular (f i)) (hb : ∀ i, B.BoundedValues (f i))
    {c : I → ℝ} (ht : ∀ i, Tendsto (f i ∘ B.atHit) atTop (𝓝 (c i)))
    {H : (I → ℝ) → E} (ha : AnalyticAt ℝ H c) :
    D.AnalyticRead (fun q => H (fun i => f i q)) := by
  have hr := AnalyticRead.pi fun i => (hf i).read hD (hb i)
  exact hr.comp hD ((hr.nearby_limit hD (tendsto_pi_nhds.mpr ht)).mono_left B.ranges_le_nearby) ha

theorem Regular.stable {f : B.Scalar} (hf : D.Regular f) (hD : D.Analytic) (hb : B.Stable f) :
    D.AnalyticRead f ∧ ∃ c : ℝ, c ≠ 0 ∧ Tendsto f B.nearby (𝓝 c) := by
  obtain ⟨c,hc,ht⟩ := hb
  have hv := Box.bounded_slice (G := f) (ht.abs.eventually (eventually_le_nhds (lt_add_one _)))
  have hr := hf.read hD hv
  exact ⟨hr,c,hc,hr.nearby_limit hD (ht.comp (tendsto_id.prodMk B.hy))⟩

theorem Regular.inv {f : B.Scalar} (hf : D.Regular f) (hD : D.Analytic)
    {a : Flags.Exponent n} (h : B.Stable (D.normalize a f)) : D.Regular f⁻¹ := by
  obtain ⟨hr,c,hc,ht⟩ := (hf.normalize a).stable hD h
  have hs := hr.comp hD (ht.mono_left B.ranges_le_nearby) (analyticAt_id.inv hc)
  refine (hs.regular.normalize a).congr (.of_forall fun q => ?_)
  change (f q / D.monomial a q)⁻¹ / D.monomial a q = (f q)⁻¹
  rw [inv_div,div_eq_mul_inv,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (D.pos a q).ne',one_mul]

end Hilbert16.Elimination.Scales

module

public import Hilbert16.Elimination.Box
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-! A uniform derivative bound along a filter of independent inputs. -/

noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Insertion
variable {V E F : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure BoundedSlope (l : Filter V) (f : V → E) : Prop where
  diff : ∀ᶠ i in l, DifferentiableAt ℝ f i
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ‖fderiv ℝ f i‖ ≤ C

namespace BoundedSlope
variable {l : Filter V} {k : Filter E} {f : V → E} {g : E → F}

theorem linear (A : V →L[ℝ] E) : BoundedSlope l A :=
  ⟨Eventually.of_forall fun _ => A.differentiableAt,‖A‖,norm_nonneg _,
    Eventually.of_forall fun _ => by rw [A.fderiv]⟩

theorem comp (hg : BoundedSlope k g) (hf : BoundedSlope l f) (ht : Tendsto f l k) : BoundedSlope l (g ∘ f) := by
  obtain ⟨C,hC,hb⟩ := hg.bound
  obtain ⟨D,hD,hc⟩ := hf.bound
  refine ⟨?_,C*D,mul_nonneg hC hD,?_⟩
  · filter_upwards [hf.diff,ht.eventually hg.diff] with z hz hx
    exact hx.comp z hz
  filter_upwards [hf.diff,ht.eventually hg.diff,ht.eventually hb,hc] with z hz hx hg hf
  rw [(hx.hasFDerivAt.comp z hz.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hg hf (norm_nonneg _) hC)

theorem map (hf : BoundedSlope l f) (A : E →L[ℝ] F) : BoundedSlope l (A ∘ f) :=
  (linear A).comp hf tendsto_map

theorem pair {v : V → F} (hf : BoundedSlope l f) (hv : BoundedSlope l v) :
    BoundedSlope l (fun z => (f z,v z)) := by
  obtain ⟨C,hC,hb⟩ := hf.bound
  obtain ⟨D,hD,hc⟩ := hv.bound
  refine ⟨?_,max C D,hC.trans (le_max_left _ _),?_⟩
  · exact (hf.diff.and hv.diff).mono fun _ h => h.1.prodMk h.2
  filter_upwards [hf.diff,hv.diff,hb,hc] with z hz hx hg hf
  rw [(hz.hasFDerivAt.prodMk hx.hasFDerivAt).fderiv,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  exact max_le_max hg hf

theorem vanish (hf : BoundedSlope l f) (ht : Tendsto f l k) (ha : ∀ᶠ y in k, DifferentiableAt ℝ g y)
    (hz : Tendsto (fderiv ℝ g) k (𝓝 0)) : Tendsto (fderiv ℝ (g ∘ f)) l (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := hf.bound
  have he : Tendsto (fun z => ‖fderiv ℝ g (f z)‖ * C) l (𝓝 0) := by
    simpa only [comp_apply,norm_zero,zero_mul] using (hz.comp ht).norm.mul_const C
  apply squeeze_zero_norm' _ he
  filter_upwards [hf.diff,ht.eventually ha,hb] with z hz hg hh
  rw [(hg.hasFDerivAt.comp z hz.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))

end BoundedSlope
end Hilbert16.Insertion

module

public import Hilbert16.Flags.ResponseGrowth
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! A dependent exponential and all its derivatives have
subexponential growth if its value does and its exponent
has subexponential jets. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

namespace Orders
include hu

theorem tuple {I : Type} [Fintype I] {f : I → ι → X → Y}
    (h : ∀ j, Orders l U a n x (f j)) : Orders l U a n x (fun i z j => f j i z) := by
  classical
  let L := fun i => ContinuousLinearMap.single ℝ (fun _ : I => Y) i
  have hh := sum hu Finset.univ (fun j _ => (h j).linear hu (L j))
  refine hh.congr (.of_forall fun i => .of_forall fun w => ?_)
  ext j
  simp [L,Pi.single_apply]

theorem pair {g : ι → X → E} (h : Orders l U a n x f) (hg : Orders l U a n x g) :
    Orders l U a n x (fun i z => (f i z,g i z)) := by
  refine ((h.linear hu (ContinuousLinearMap.inl ℝ Y E)).add hu
    (hg.linear hu (ContinuousLinearMap.inr ℝ Y E))).congr (.of_forall fun i => .of_forall fun w => ?_)
  simp

variable {v : ι → ℂ} {F : ι → X → ℂ}
omit hu in
theorem scale (h : Orders l U a n x F) (hv : Rate l U 0 v) :
    Orders l U a n x (fun i => v i • F i) := by
  refine ⟨h.smooth.mono fun i hi => hi.const_smul (v i),fun k hk => ?_⟩
  rw [← zero_add a]
  refine hv.product (h.bound k hk) ?_
  filter_upwards [h.smooth] with i hi
  rw [iteratedFDeriv_const_smul_apply (hi.of_le (by exact_mod_cast hk)),norm_smul]

theorem exp (h : Orders l U 0 n x F) (hv : Rate l U 0 (fun i => Complex.exp (F i (x i)))) :
    Orders l U 0 n x (fun i => Complex.exp ∘ F i) := by
  let b := fun i => F i (x i)
  let G := F + (fun i _ => - b i)
  have ht : Orders l U 0 n x G := h.add hu (const h.value.neg)
  have he : Tendsto (fun i => G i (x i)) l (𝓝 0) := tendsto_const_nhds.congr' (.of_forall fun _ => by simp [G,b])
  have ha : AnalyticAt ℝ Complex.exp 0 := (analyticAt_id.cexp : AnalyticAt ℂ (Complex.exp ∘ id) (0:ℂ)).restrictScalars
  have hh := (analytic hu ha he).comp (f := G) hu ht
  refine (hh.scale hv).congr (.of_forall fun i => .of_forall fun w => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,comp_apply,← Complex.exp_add,G,b,Pi.add_apply]
  congr 1; abel
end Orders

end Hilbert16.Flags.Response

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Hilbert16.Interior.Probe
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

/-!
# Propagation of a finite set of derivative tests along a path

For every choice of continuous controls the vector of generators
solves a linear equation. Local uniqueness at the all-zero initial
condition propagates their vanishing along the curve.
-/

noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.Probe

variable {κ ι : Type} [Fintype κ] [Fintype ι]

abbrev Vec (κ : Type) := κ → ℝ

def mat (z : κ → κ → ℝ) : Vec κ →L[ℝ] Vec κ :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of z))

theorem mat_apply (z : κ → κ → ℝ) (u : Vec κ) (i : κ) :
    mat z u i = ∑ j, z i j*u j := rfl

theorem mat_continuous : Continuous (mat (κ := κ)) := by
  let L : (κ → κ → ℝ) →ₗ[ℝ] (Vec κ →L[ℝ] Vec κ) := {
    toFun := mat
    map_add' := by intro x y; ext u i; simp [mat_apply,add_mul,Finset.sum_add_distrib]
    map_smul' := by intro c x; ext u i; simp [mat_apply,Finset.mul_sum,mul_assoc] }
  exact L.continuous_of_finiteDimensional

theorem zero_path {a : ℝ} {y : ℝ → Vec κ} {q : ℝ → κ → κ → ℝ}
    (hq : ContinuousAt q a) (h₀ : y a = 0)
    (hy : ∀ᶠ t in 𝓝 a, ∀ i, HasDerivAt (fun s => y s i) (∑ j, q t i j * y t j) t) :
    y =ᶠ[𝓝 a] 0 := by
  let A := fun t => mat (q t)
  have hc : ContinuousAt A a := mat_continuous.continuousAt.comp hq
  have h : ∀ᶠ t in 𝓝 a, ‖A t‖₊ < ‖A a‖₊ + 1 :=
    hc.nnnorm.eventually_lt continuousAt_const (lt_add_one _)
  refine ODE_solution_unique_of_eventually (v := fun t z => A t z)
    (s := fun _ => univ) (K := ‖A a‖₊ + 1) ?_ ?_ ?_ h₀
  · exact h.mono fun t ht => ((A t).lipschitzWith.weaken ht.le).lipschitzOnWith
  · exact hy.mono fun t ht => ⟨hasDerivAt_pi.mpr ht,mem_univ _⟩
  exact Eventually.of_forall fun t => ⟨by simp,mem_univ _⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ι → E → E} {f : E → ℝ} {x : E} {S : Finset (List ι)}

theorem Closed.path (h : Closed v f S x) (hv : ∀ i, AnalyticAt ℝ (v i) x)
    (hf : AnalyticAt ℝ f x) (hz : ∀ w ∈ S, test v f w x = 0) {γ : ℝ → E} {a : ℝ}
    {p : ℝ → ι → ℝ} (hp : ContinuousAt p a) (hx : γ a = x)
    (hd : ∀ᶠ t in 𝓝 a, HasDerivAt γ (∑ i, p t i • v i (γ t)) t) :
    f ∘ γ =ᶠ[𝓝 a] 0 := by
  classical
  let u := fun w : ↥S => test v f w.val
  choose c hc he using h.2
  let y := fun t w => u w (γ t)
  let q := fun t w j => ∑ i, p t i * c w i j (γ t)
  have hγ : Tendsto γ (𝓝 a) (𝓝 x) := hx ▸ hd.self_of_nhds.continuousAt.tendsto
  have hq : ContinuousAt q a := by
    refine continuousAt_pi.mpr fun w => continuousAt_pi.mpr fun j => ?_
    exact tendsto_finsetSum _ fun i _ =>
      ((continuous_apply i).continuousAt.comp hp).mul ((hc w i j).continuousAt.comp_of_eq
        hd.self_of_nhds.continuousAt hx)
  have h₀ : y a = 0 := by funext w; simpa [y,u,hx] using hz w.val w.property
  have hy : ∀ᶠ t in 𝓝 a, ∀ w, HasDerivAt (fun s => y s w) (∑ j, q t w j * y t j) t := by
    refine eventually_all.mpr fun w : ↥S => ?_
    filter_upwards [hd,hγ.eventually (analytic hv hf w.val).eventually_analyticAt,
      hγ.eventually (eventually_all.mpr (he w))] with t hd hu he
    refine (hu.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
    simp only [map_sum,map_smul,smul_eq_mul]
    change ∑ i, p t i * test v f (i::w.val) (γ t) = _
    simp_rw [he,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [q,y,u,Finset.sum_mul,mul_assoc]
  exact (zero_path hq h₀ hy).mono fun _ ht => congrFun ht ⟨[],h.1⟩

end Hilbert16.Probe

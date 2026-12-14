module

public import Hilbert16.Transfer.Charts.RealForm
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-! Uniqueness over the real form by analytic continuation
on the complex line joining the real projection to the given point. -/

noncomputable section
namespace Hilbert16.Transfer
open Flags Filter Set Topology
variable {X X' Y Y' : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedSpace ℂ Y'] [IsScalarTower ℝ ℂ Y']

namespace RealForm
variable (D : RealForm X Y)

lemma reals : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  simpa using hx

def tube (U : Set Y) := U ∩ (D.toC ∘ D.re) ⁻¹' U

lemma open_tube {U : Set Y} (ho : IsOpen U) : IsOpen (D.tube U) :=
  ho.inter (ho.preimage (D.toC.continuous.comp D.re.continuous))

@[simp] lemma toC_mem {U : Set Y} {x : X} : D.toC x ∈ D.tube U ↔ D.toC x ∈ U := by simp [tube,D.left]

theorem identity {F G : Y → ℂ} {U : Set Y} (ho : IsOpen U) (hv : Convex ℝ U)
    (hf : AnalyticOnNhd ℂ F U) (hg : AnalyticOnNhd ℂ G U)
    (he : ∀ x, D.toC x ∈ U → F (D.toC x)=G (D.toC x)) : EqOn F G (D.tube U) := by
  intro y hy
  obtain ⟨v,hv'⟩ := D.split y
  let a := D.toC (D.re y)
  let b := D.toC v
  let f : ℂ → Y := fun z => a + z • b
  have hi : f Complex.I = y := hv'.symm
  let O := f ⁻¹' U
  have ha (z) : AnalyticAt ℂ f z := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h₀ : (0:ℂ) ∈ O := by simpa [O,f,a] using hy.2
  have hc : Convex ℝ O := by
    intro u hu w hw s t hs ht hst
    change a+(s • u+t • w) • b ∈ U
    have he : a+(s • u+t • w) • b = s • f u + t • f w := by
      simp only [f,add_smul,smul_add,smul_assoc]
      rw [add_add_add_comm,← add_smul,hst,one_smul]
    rw [he]
    exact hv hu hw hs ht hst
  have hu : ∃ᶠ z in 𝓝[≠] (0:ℂ), F (f z) = G (f z) := by
    have hp : ∀ᶠ z : ℝ in 𝓝[≠] 0, F (f z) = G (f z) := by
      have hb := (ha 0).continuousAt.eventually (ho.eventually_mem h₀)
      filter_upwards [reals.eventually (hb.filter_mono nhdsWithin_le_nhds)] with z hz
      have he' : f z = D.toC (D.re y + z • v) := by
        rw [map_add,map_smul]
        exact congrArg (a+·) (IsScalarTower.algebraMap_smul ℂ z b)
      rw [he'] at hz ⊢
      exact he _ hz
    exact fun hn => hp.frequently (reals.eventually hn)
  have hh := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (U := O)
    (fun z hz => (hf _ hz).comp (ha z)) (fun z hz => (hg _ hz).comp (ha z))
    hc.isPreconnected h₀ hu (show Complex.I ∈ O by simpa [O,hi] using hy.1)
  simpa only [Function.comp_apply,hi] using hh

end RealForm
end Hilbert16.Transfer


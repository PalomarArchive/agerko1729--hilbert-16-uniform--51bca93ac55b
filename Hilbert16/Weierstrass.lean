module

public import Hilbert16.Weierstrass.Lift
public import Hilbert16.Weierstrass.Polynomial

@[expose] public section

/-!
# Local real analytic Weierstrass preparation

Separate the last variable in the convergent analytic series, then
factor its bounded sequence of coefficients by inverting multiplication
by a monic polynomial. Undoing the initial scaling gives the local
factorization of the original function with an analytic nonvanishing
unit and analytic coefficients vanishing at the base point.
-/

open Filter
open scoped Topology

namespace Hilbert16

open Weierstrass

private theorem ev_multiply (m : ℕ) (z : Coeffs m × B) (t : ℝ)
    (ht : ∀ n b, ev t (shift n b) = t ^ n * ev t b) :
    ev t (multiply m z) = (t ^ m + ∑ i : Fin m, z.1 i * t ^ (i : ℕ)) * ev t z.2 := by
  simp [multiply, map_add, map_sum, map_smul, ht, add_mul, Finset.sum_mul, mul_assoc]

private theorem rescale (m : ℕ) (r : ℝ) (hr : r ≠ 0) (c : Fin m → ℝ) (t : ℝ) :
    (t / r) ^ m + (∑ i, c i * (t / r) ^ (i : ℕ)) =
      (t ^ m + ∑ i, (c i * r ^ m / r ^ (i : ℕ)) * t ^ (i : ℕ)) / r ^ m := by
  rw [div_pow, add_div]
  congr 1
  rw [div_eq_mul_inv (∑ _, _) _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow]
  field_simp

/-- Weierstrass preparation in the final real variable. The parameters
can range over an arbitrary real normed space. -/
theorem exists_weierstrass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {a : E} (hf : AnalyticAt ℝ f (a,0))
    (hord : ¬ (fun t : ℝ => f (a,t)) =ᶠ[𝓝 0] 0) :
    ∃ (m : ℕ) (c : E → Fin m → ℝ) (u : E × ℝ → ℝ),
      AnalyticAt ℝ c a ∧ c a = 0 ∧ AnalyticAt ℝ u (a,0) ∧ u (a,0) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (a,0), f z = (z.2 ^ m + ∑ i : Fin m, c z.1 i * z.2 ^ (i : ℕ)) * u z := by
  obtain ⟨r, b, hr, hb, he⟩ := exists_lift hf
  have hne : b a ≠ 0 := by
    intro hh
    apply hord
    have ha : Tendsto (fun t : ℝ => (a,t)) (𝓝 0) (𝓝 (a,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ha.eventually he] with t ht
    simpa [hh] using ht
  obtain ⟨m, F, hF, hc, hu, hm⟩ := invert_multiply (b a) hne
  let g := F ∘ b
  have hg : AnalyticAt ℝ g a := hF.comp hb
  let c : E → Fin m → ℝ := fun x i => (g x).1 i * r ^ m / r ^ (i : ℕ)
  let u : E × ℝ → ℝ := fun z => ev (z.2 / r) (g z.1).2 / r ^ m
  have hca : AnalyticAt ℝ c a := by
    refine AnalyticAt.pi fun i => ?_
    have hp : AnalyticAt ℝ (fun x => (g x).1 i) a :=
      ((ContinuousLinearMap.proj i : Coeffs m →L[ℝ] ℝ).analyticAt _).comp (analyticAt_fst.comp hg)
    exact (hp.mul analyticAt_const).div_const
  have hta : AnalyticAt ℝ (fun z : E × ℝ => z.2 / r) (a,0) :=
    analyticAt_snd.div_const
  have hga : AnalyticAt ℝ (fun z : E × ℝ => (g z.1).2) (a,0) := by
    have hf' : AnalyticAt ℝ (Prod.fst : E × ℝ → E) (a,0) := analyticAt_fst
    have hgf := hg.comp_of_eq hf' rfl
    exact analyticAt_snd.comp hgf
  have hua : AnalyticAt ℝ u (a,0) := by
    have h' := (analyticAt_ev (g a).2).comp_of_eq (hta.prod hga) (by simp)
    exact h'.div_const
  refine ⟨m, c, u, hca, ?_, hua, ?_, ?_⟩
  · ext i; simp [c, g, hc]
  · simpa [u, g] using div_ne_zero hu (pow_ne_zero m hr.ne')
  · have ht : Tendsto (fun z : E × ℝ => z.2 / r) (𝓝 (a,0)) (𝓝 0) := by
      simpa using hta.continuousAt.tendsto
    have hba : Tendsto (fun z : E × ℝ => b z.1) (𝓝 (a,0)) (𝓝 (b a)) :=
      hb.continuousAt.tendsto.comp continuousAt_fst.tendsto
    filter_upwards [he, ht.eventually eventually_ev, hba.eventually hm] with z hez ht' hm'
    rw [hez, ← hm', ev_multiply _ _ _ ht'.1, rescale _ _ hr.ne', div_mul_eq_mul_div,
      mul_div_assoc]
    rfl

end Hilbert16

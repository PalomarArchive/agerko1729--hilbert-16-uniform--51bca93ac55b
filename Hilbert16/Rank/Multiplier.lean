module

public import Hilbert16.Rank.Flux
public import Hilbert16.Rank.Cyclic

@[expose] public section

/-!
# Hyperbolicity and cyclic holonomy (Proposition 13.46, Step 1)

The area factors telescope at the cuts. The product of the
passage derivatives is the exponential of mean divergence
times total travel time. This avoids identifying Poincaré maps
on different transverse sections. It also allows a cycle to
be traversed more than once.
-/

open Dulac Set Filter Function
open scoped Topology

namespace Hilbert16.Holonomy

noncomputable section

variable {X : Plane → Plane} {C : Set Plane}

theorem Density.mean_ne_zero (D : Density X C) (ha : AnalyticOnNhd ℝ X univ)
    (hh : IsHyperbolicOrbit X C) : D.mean ≠ 0 := by
  obtain ⟨_,x,v,r,ψ,τ,H,htr,hfix,hH,hs,he,ht,_⟩ := hh
  let σ := Rotation.point x v
  have hm : σ r ∈ C := by
    rw [he]
    exact ⟨0,⟨le_rfl,ht.self_of_nhds.1.pos⟩,ht.self_of_nhds.1.start⟩
  have hσ (t) : HasDerivAt σ v t := by
    exact (((hasDerivAt_id' t).smul_const v).const_add x).congr_deriv (one_smul _ _)
  have hn : D.factor σ r ≠ 0 := D.factor_ne (by rw [(hσ r).deriv]; exact htr)
  have heq := D.flux ha hm hH.differentiableAt (hσ _).differentiableAt ht
  intro hz
  rw [hfix,hz,zero_mul,Real.exp_zero] at heq
  exact hs (mul_right_cancel₀ hn heq)

def Density.reverse (D : Density X C) : Density (-X) C where
  mean := -D.mean
  potential := D.potential
  γ := fun t => D.γ (-t)
  covers := by
    apply Eq.trans _ D.covers
    ext x
    constructor
    · rintro ⟨t,ht⟩; exact ⟨-t,ht⟩
    rintro ⟨t,ht⟩
    exact ⟨-t,by simpa using ht⟩
  ode t := by
    refine ((D.ode (-t)).scomp t (hasDerivAt_id' t).neg).congr_deriv ?_
    simp
  law t := by
    refine ((D.law (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv ?_
    simp [divg,Rotation.trace,fderiv_neg]
    ring

/-- A cyclic chain listed along the flow. For a chain listed
against the flow, use `-X`. -/
structure Chain (X : Plane → Plane) (C : Set Plane) {k : ℕ} (H : Fin (k+1) → ℝ → ℝ) where
  σ : Fin (k+1) → ℝ → Plane
  ψ : Fin (k+1) → Plane → Plane
  τ : Fin (k+1) → ℝ → ℝ
  cut : ∀ i, σ i 0 ∈ C
  regular : ∀ i, DifferentiableAt ℝ (σ i) 0
  transverse : ∀ i, det (X (σ i 0)) (deriv (σ i) 0) ≠ 0
  analytic : ∀ i, AnalyticAt ℝ (H i) 0
  fixes : ∀ i, H i 0 = 0
  link : ∀ i, ∀ᶠ r in 𝓝 (0:ℝ), Travels X (σ i) (ψ i) (τ i) r ∧
    ψ i (r,τ i r) = σ (finRotate (k+1) i) (H i r)

namespace Chain

variable {k : ℕ} {H : Fin (k+1) → ℝ → ℝ}

theorem product (B : Chain X C H) (D : Density X C) (ha : AnalyticOnNhd ℝ X univ) :
    ∏ i, deriv (H i) 0 = Real.exp (D.mean * ∑ i, B.τ i 0) := by
  let g := fun i => D.factor (B.σ i) 0
  let ρ := finRotate (k+1)
  have he (i) : deriv (H i) 0 * g (ρ i) = Real.exp (D.mean * B.τ i 0) * g i := by
    have hh : DifferentiableAt ℝ (B.σ (ρ i)) (H i 0) := by rw [B.fixes]; exact B.regular _
    have h := D.flux ha (B.cut i) (B.analytic i).differentiableAt hh (B.link i)
    rw [B.fixes] at h
    exact h
  have hn : ∏ i, g i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => D.factor_ne (B.transverse i)
  apply mul_right_cancel₀ hn
  rw [Finset.mul_sum,Real.exp_sum]
  have hh : (∏ i, deriv (H i) 0 * g (ρ i)) = ∏ i, Real.exp (D.mean * B.τ i 0) * g i :=
    Finset.prod_congr rfl fun i _ => he i
  simpa only [Finset.prod_mul_distrib,Equiv.prod_comp ρ g] using hh

theorem product_ne (B : Chain X C H) (D : Density X C)
    (ha : AnalyticOnNhd ℝ X univ) (h : D.mean ≠ 0) : ∏ i, deriv (H i) 0 ≠ 1 := by
  have hp : 0 < ∑ i, B.τ i 0 :=
    Finset.sum_pos (fun i _ => (B.link i).self_of_nhds.1.pos) Finset.univ_nonempty
  rw [B.product D ha,← Real.exp_zero]
  exact Real.exp_injective.ne (mul_ne_zero h hp.ne')

theorem multiplier (B : Chain X C H) (ha : AnalyticOnNhd ℝ X univ)
    (hh : IsHyperbolicOrbit X C) : ∏ i, deriv (H i) 0 ≠ 1 := by
  obtain ⟨D⟩ := density ha hh.1
  exact B.product_ne D ha (D.mean_ne_zero ha hh)

theorem multiplier_reverse (B : Chain (-X) C H) (ha : AnalyticOnNhd ℝ X univ)
    (hh : IsHyperbolicOrbit X C) : ∏ i, deriv (H i) 0 ≠ 1 := by
  obtain ⟨D⟩ := density ha hh.1
  exact B.product_ne D.reverse ha.neg (neg_ne_zero.mpr (D.mean_ne_zero ha hh))

end Chain
end
end Hilbert16.Holonomy

module

public import Hilbert16.Interior.Weights

@[expose] public section

/-!
# Profile decomposition with rational frequencies (§12.24(c))

At an arbitrary ordinary parameter, write
`f = (λ + D_X) H + R`, where `(λ + D_X) R = 0`.
-/

namespace Hilbert16.Interior.Diagonal

open Set Filter Function
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}

def vector (r : Fin n → ℚ) (x : Space P n) : Space P n := (0,fun i => (r i:ℝ)*x.2 i)

omit [NormedSpace ℝ P] in
@[simp] theorem vector_zero (r : Fin n → ℚ) (p : P) : vector r (p,0) = 0 := by ext <;> simp [vector]

theorem analytic_vector (r : Fin n → ℚ) (w : Space P n) : AnalyticAt ℝ (vector r) w :=
  analyticAt_const.prod (analyticAt_pi_iff.mpr fun i =>
    analyticAt_const.mul (analyticAt_pi_iff.mp analyticAt_snd i))

def lie (r : Fin n → ℚ) (f : Space P n → ℝ) (x : Space P n) := fderiv ℝ f x (vector r x)

theorem rational (r : Fin n → ℚ) (l : ℚ) {f : Space P n → ℝ} {p : P} (hf : AnalyticAt ℝ f (p,0)) :
    ∃ H R : Space P n → ℝ, AnalyticAt ℝ H (p,0) ∧ AnalyticAt ℝ R (p,0) ∧
      (l = 0 → H (p,0) = 0) ∧ ∀ᶠ x in 𝓝 (p,0), f x = (l:ℝ)*H x + lie r H x + R x ∧
        (l:ℝ)*R x + lie r R x = 0 := by
  obtain ⟨d,hd,hg⟩ := denominator (insert l (Finset.univ.image r))
  obtain ⟨m,hm⟩ := hg l (Finset.mem_insert_self ..)
  have hr (i) : ∃ k : ℤ, (d:ℝ)*(r i:ℝ) = k := hg _ (by simp)
  choose u hu using hr
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let D := profile (P := P) u
  let w : Space P n := (p,0)
  let k := fun x : Space P n => x+w
  let j := fun x : Space P n => x-w
  have hk : AnalyticAt ℝ k 0 := analyticAt_id.add analyticAt_const
  have hj : AnalyticAt ℝ j w := analyticAt_id.sub analyticAt_const
  have hj₀ : j w = 0 := sub_self _
  have hvel (x) : D.velocity (j x) = (d:ℝ) • vector r x := by
    rw [profile_velocity]
    ext i
    · simp [vector]
    simp [j,w,vector,← hu,mul_assoc]
  obtain ⟨H,R,hH,hR,h₀,he⟩ := D.decompose m (hf.comp_of_eq hk (zero_add w))
  let H' := fun x => (d:ℝ)*H (j x)
  let R' := R ∘ j
  refine ⟨H',R',analyticAt_const.mul (hH.comp_of_eq hj hj₀),hR.comp_of_eq hj hj₀,?_,?_⟩
  · intro hl
    have hz : m = 0 := by simpa [hl] using hm.symm
    change (d:ℝ)*H (j w) = 0
    rw [hj₀,h₀ hz,mul_zero]
  have hT : Tendsto j (𝓝 w) (𝓝 0) := hj₀ ▸ hj.continuousAt.tendsto
  filter_upwards [hT.eventually he,hT.eventually hH.eventually_analyticAt,hT.eventually hR.eventually_analyticAt]
    with x hx hy hz
  have hJ : HasFDerivAt j (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const w
  have hdH : lie r H' x = (d:ℝ)*fderiv ℝ H (j x) (vector r x) := by
    have h := ((hy.differentiableAt.hasFDerivAt.comp x hJ).const_mul (d:ℝ)).fderiv
    change fderiv ℝ H' x = _ at h
    rw [lie,h]
    rfl
  have hdR : lie r R' x = fderiv ℝ R (j x) (vector r x) := by
    rw [lie,show fderiv ℝ R' x = _ from (hz.differentiableAt.hasFDerivAt.comp x hJ).fderiv]
    rfl
  rw [hvel,← hm,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hx
  have hi : (f ∘ k) (j x) = f x := by simp [k,j]
  rw [hi] at hx
  rw [hdH,hdR]
  change f x = (l:ℝ)*((d:ℝ)*H (j x)) + _ + R (j x) ∧ (l:ℝ)*R (j x) + _ = 0
  refine ⟨by linarith [hx.1],?_⟩
  apply (mul_eq_zero.mp ?_).resolve_left hd'
  linarith [hx.2]

end
end Hilbert16.Interior.Diagonal

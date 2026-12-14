module

public import Hilbert16.Interior.Rational
public import Dulac.Dynamics.Passage

@[expose] public section

/-! # Profile inversion at a corrected logarithmic clock -/

namespace Hilbert16.Interior.Diagonal

open Filter Set Function
open scoped Topology ContDiff

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
  (r : Fin n → ℚ)

def warp (g : Space P n → ℝ) (w : Space P n) : Space P n :=
  (w.1,fun i => w.2 i * Real.exp ((r i:ℝ)*g w))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
@[simp] theorem warp_zero (g : Space P n → ℝ) (p : P) : warp r g (p,0) = (p,0) := by
  ext <;> simp [warp]

variable {g : Space P n → ℝ} {w : Space P n} {p : P}

theorem analytic_warp (h : AnalyticAt ℝ g w) : AnalyticAt ℝ (warp r g) w :=
  analyticAt_fst.prod (analyticAt_pi_iff.mpr fun i =>
    (analyticAt_pi_iff.mp analyticAt_snd i).mul (analyticAt_const.mul h).rexp')

theorem derivative_warp (h : AnalyticAt ℝ g w) (v : Space P n) :
    fderiv ℝ (warp r g) w v = (v.1,fun i =>
      Real.exp ((r i:ℝ)*g w)*(v.2 i+w.2 i*(r i:ℝ)*fderiv ℝ g w v)) := by
  have ha := (analytic_warp r h).differentiableAt.hasFDerivAt
  refine Prod.ext ?_ (funext fun i => ?_)
  · have hf := ha.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := w))
    exact DFunLike.congr_fun hf v
  let L := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ P (Fin n → ℝ))
  have hf := L.hasFDerivAt.comp w ha
  have he := (h.differentiableAt.hasFDerivAt.const_mul (r i:ℝ)).exp
  have hd := (L.hasFDerivAt (x := w)).mul he
  have hh := DFunLike.congr_fun (hf.unique hd) v
  simp [L] at hh
  linarith

theorem warped_vector (h : AnalyticAt ℝ g w) :
    fderiv ℝ (warp r g) w (vector r w) = (1+lie r g w) • vector r (warp r g w) := by
  rw [derivative_warp _ h]
  ext i
  · simp [vector]
  simp [vector,warp,lie]
  ring

theorem warp_id (h : AnalyticAt ℝ g (p,0)) (hg : g (p,0) = 0) :
    HasFDerivAt (warp r g) (ContinuousLinearEquiv.refl ℝ (Space P n) : Space P n →L[ℝ] Space P n)
      (p,0) := by
  refine (analytic_warp r h).differentiableAt.hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  rw [derivative_warp _ h]
  simp [hg]

theorem inverse_warp [CompleteSpace P] (h : AnalyticAt ℝ g (p,0)) (hg : g (p,0) = 0) :
    ∃ inv : Space P n → Space P n, AnalyticAt ℝ inv (p,0) ∧ inv (p,0) = (p,0) ∧
      (∀ᶠ x in 𝓝 (p,0), inv (warp r g x) = x) ∧ (∀ᶠ y in 𝓝 (p,0), warp r g (inv y) = y) := by
  have hd := warp_id r h hg
  have hc := (analytic_warp r h).contDiffAt (n := ω)
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' hd hω
  let c := hc.localInverse hd hω
  have hl : ∀ᶠ x in 𝓝 (p,0), c (warp r g x) = x := hs.eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (warp r g (p,0)), warp r g (c y) = y := hs.eventually_right_inverse
  have hb : AnalyticAt ℝ c (warp r g (p,0)) := (hc.to_localInverse hd hω).analyticAt
  have he := hl.self_of_nhds
  rw [warp_zero] at hr hb he
  exact ⟨c,hb,he,hl,hr⟩

end
end Hilbert16.Interior.Diagonal

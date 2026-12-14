module

public import Hilbert16.Interior.Primitive

@[expose] public section

/-!
# Linearizing a moving simple root (Construction 12.24(a))

Two analytic divisions remove the apparent pole of
`b/f − 1/(z−c)`. The analytic primitive vanishes at
the root, so the linearizer has derivative one there.
Both it and its inverse depend analytically on all
ordinary parameters and profiles locally.
-/

namespace Hilbert16.Interior.Root

open Dulac Set Filter Function
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {p : P} {f : P × ℝ → ℝ} {x : ℝ}

def slope (f : P × ℝ → ℝ) (w : P × ℝ) := deriv (fun t => f (w.1,t)) w.2

theorem centered (hf : AnalyticAt ℝ f (p,0)) (hz : ∀ᶠ a in 𝓝 p, f (a,0) = 0)
    (hn : slope f (p,0) ≠ 0) : ∃ b : P → ℝ, ∃ ψ : P × ℝ → ℝ,
    AnalyticAt ℝ b p ∧ AnalyticAt ℝ ψ (p,0) ∧
    (∀ᶠ a in 𝓝 p, HasDerivAt (fun t => f (a,t)) (b a) 0 ∧ ψ (a,0) = 0 ∧
      HasDerivAt (fun t => ψ (a,t)) 1 0) ∧
    ∀ᶠ w in 𝓝 (p,(0:ℝ)), f w * slope ψ w = b w.1 * ψ w := by
  obtain ⟨A,hA,h₁,hd⟩ := divide hf
  obtain ⟨K,hK,h₂,_⟩ := divide hA
  have he : A (p,0) ≠ 0 := hd.self_of_nhds.deriv ▸ hn
  let b := fun a => A (a,0)
  let g := fun w => -K w / A w
  have hg : AnalyticAt ℝ g (p,0) := hK.neg.div hA he
  obtain ⟨H,hH,hz',hD⟩ := integrate hg
  let ψ := fun w : P × ℝ => w.2 * Real.exp (H w)
  have hψ : AnalyticAt ℝ ψ (p,0) := analyticAt_snd.mul hH.rexp'
  have ht : ∀ᶠ w in 𝓝 (p,(0:ℝ)), HasDerivAt (fun t => ψ (w.1,t))
      (Real.exp (H w) * (1+w.2*g w)) w.2 := by
    filter_upwards [hD] with w hw
    exact ((hasDerivAt_id' w.2).mul hw.exp).congr_deriv (by ring)
  have hk : AnalyticAt ℝ (fun a => (a,(0:ℝ))) p := analyticAt_id.prod analyticAt_const
  refine ⟨b,ψ,hA.comp_of_eq hk rfl,hψ,?_,?_⟩
  · filter_upwards [hd,hz',hk.continuousAt.eventually ht] with a ha hz'' hh
    exact ⟨ha,by simp [ψ],by simpa [hz''] using hh⟩
  filter_upwards [h₁,h₂,continuousAt_fst.tendsto.eventually hz,hA.continuousAt.eventually_ne he,ht]
    with w hw₁ hw₂ hw₀ hw hψ'
  rw [hw₁,hw₀,zero_add,slope,hψ'.deriv]
  unfold ψ g b
  field_simp
  linear_combination w.2 * hw₂

theorem inverse (hf : AnalyticAt ℝ f (p,x)) (hz : f (p,x) = 0) (hn : slope f (p,x) ≠ 0) :
    ∃ g : P × ℝ → ℝ, AnalyticAt ℝ g (p,0) ∧ g (p,0) = x ∧
      (∀ᶠ w in 𝓝 (p,(0:ℝ)), f (w.1,g w) = w.2) ∧
      (∀ᶠ w in 𝓝 (p,x), g (w.1,f w) = w.2) := by
  let G := fun u : (P × ℝ) × ℝ => f (u.1.1,u.2)-u.1.2
  have ha : AnalyticAt ℝ G ((p,0),x) :=
    (hf.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl).sub
      (analyticAt_snd.comp analyticAt_fst)
  have hd : deriv (fun t => G ((p,0),t)) x ≠ 0 := by simpa [G,slope] using hn
  obtain ⟨g,h₀,hg,h₁,h₂⟩ := analytic_event ha hd
  refine ⟨g,hg,h₀,?_,?_⟩
  · filter_upwards [h₁] with u hu
    simpa [G,hz,sub_eq_zero] using hu
  let k := fun w : P × ℝ => ((w.1,f w),w.2)
  have hk : ContinuousAt k (p,x) := (continuousAt_fst.prodMk hf.continuousAt).prodMk continuousAt_snd
  have hk₀ : k (p,x) = ((p,0),x) := by simp [k,hz]
  filter_upwards [hk.eventually (hk₀.symm ▸ h₂)] with w hw
  exact hw.mp (by simp [G,k,hz])

end
end Hilbert16.Interior.Root

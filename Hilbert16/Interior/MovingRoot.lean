module

public import Hilbert16.Interior.Linearizer
public import Hilbert16.Datum

@[expose] public section

/-! # Analytic state change, inverse and the moving-root term (equation 12.4) -/

namespace Hilbert16.Interior.Root

open Dulac Set Filter Function
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : P} {f : P × ℝ → ℝ} {x : ℝ}

structure Change (f : P × ℝ → ℝ) (p : P) (x : ℝ) where
  c : P → ℝ
  b : P → ℝ
  ψ : P × ℝ → ℝ
  inv : P × ℝ → ℝ
  hc : AnalyticAt ℝ c p
  hb : AnalyticAt ℝ b p
  hψ : AnalyticAt ℝ ψ (p,x)
  hinv : AnalyticAt ℝ inv (p,0)
  initial : c p = x
  anchor : inv (p,0) = x
  simple : b p ≠ 0
  root : ∀ᶠ a in 𝓝 p,
    f (a,c a) = 0 ∧ b a = slope f (a,c a) ∧ ψ (a,c a) = 0 ∧ slope ψ (a,c a) = 1
  conjugacy : ∀ᶠ w in 𝓝 (p,x), f w * slope ψ w = b w.1 * ψ w
  left : ∀ᶠ w in 𝓝 (p,x), inv (w.1,ψ w) = w.2
  right : ∀ᶠ w in 𝓝 (p,(0:ℝ)), ψ (w.1,inv w) = w.2

theorem linearize [CompleteSpace P] (hf : AnalyticAt ℝ f (p,x))
    (hf₀ : f (p,x) = 0) (hn : slope f (p,x) ≠ 0) : Nonempty (Change f p x) := by
  obtain ⟨c,h₀,hc,hf',_⟩ := analytic_event hf hn
  let k := fun w : P × ℝ => (w.1,w.2 + c w.1)
  let j := fun w : P × ℝ => (w.1,w.2 - c w.1)
  have hk : AnalyticAt ℝ k (p,0) :=
    analyticAt_fst.prod (analyticAt_snd.add (hc.comp_of_eq analyticAt_fst rfl))
  have hj : AnalyticAt ℝ j (p,x) :=
    analyticAt_fst.prod (analyticAt_snd.sub (hc.comp_of_eq analyticAt_fst rfl))
  have hk₀ : k (p,0) = (p,x) := by simp [k,h₀]
  have hj₀ : j (p,x) = (p,0) := by simp [j,h₀]
  let F := f ∘ k
  have hz : ∀ᶠ a in 𝓝 p, F (a,0) = 0 := by simpa [F,k,hf₀] using hf'
  have hd (a) : slope F (a,0) = slope f (a,c a) := by
    simpa [slope,F,k] using deriv_comp_add_const (fun t => f (a,t)) (c a) 0
  have hn' : slope F (p,0) ≠ 0 := by rwa [hd,h₀]
  obtain ⟨b,φ,hb,hφ,hr,he⟩ := centered (hf.comp_of_eq hk hk₀) hz hn'
  let ψ := φ ∘ j
  have hψ : AnalyticAt ℝ ψ (p,x) := hφ.comp_of_eq hj hj₀
  have hv (w) : slope ψ w = slope φ (j w) :=
    deriv_comp_sub_const (fun t => φ (w.1,t)) (c w.1) w.2
  have hr' : ∀ᶠ a in 𝓝 p, f (a,c a) = 0 ∧ b a = slope f (a,c a) ∧
      ψ (a,c a) = 0 ∧ slope ψ (a,c a) = 1 := by
    filter_upwards [hf',hr] with a ha h
    have hi : j (a,c a) = (a,0) := by simp [j]
    exact ⟨ha.trans hf₀,h.1.deriv.symm.trans (hd a),by simpa [ψ,hi] using h.2.1,
      by rw [hv,hi]; exact h.2.2.deriv⟩
  have hi := hr'.self_of_nhds
  rw [h₀] at hi
  obtain ⟨v,ha,hv₀,hv₁,hv₂⟩ := inverse hψ hi.2.2.1 (by rw [hi.2.2.2]; exact one_ne_zero)
  refine ⟨⟨c,b,ψ,v,hc,hb,hψ,ha,h₀,hv₀,hi.2.1.symm ▸ hn,hr',?_,hv₂,hv₁⟩⟩
  filter_upwards [hj.continuousAt.eventually (hj₀.symm ▸ he)] with w hw
  rw [hv]
  simpa [ψ,k,j] using hw

variable (D : Change f p x) (X : P → P)

/-- Profile contribution in the new coordinate. -/
def Change.force (w : P × ℝ) :=
  fderiv ℝ D.ψ (w.1,D.inv w) (X w.1,0)

theorem Change.analytic_force (hX : AnalyticAt ℝ X p) :
    AnalyticAt ℝ (D.force X) (p,0) := by
  have ha : AnalyticAt ℝ (fun w : P × ℝ => (X w.1,(0:ℝ))) (p,0) :=
    (hX.comp_of_eq analyticAt_fst rfl).prod analyticAt_const
  have hg : AnalyticAt ℝ (fun w : P × ℝ => (w.1,D.inv w)) (p,0) := analyticAt_fst.prod D.hinv
  exact analytic_bilin (ContinuousLinearMap.apply ℝ ℝ) ha
    (D.hψ.fderiv.comp_of_eq hg (Prod.ext rfl D.anchor))

theorem Change.force_zero {a : P} (h : X a = 0) (z : ℝ) : D.force X (a,z) = 0 := by
  simp [force,h,Prod.mk_zero_zero]

theorem Change.transport : ∀ᶠ w in 𝓝 (p,x), ∀ A : ℝ,
    fderiv ℝ D.ψ w (X w.1,A*f w) = A*D.b w.1*D.ψ w + D.force X (w.1,D.ψ w) := by
  filter_upwards [D.hψ.eventually_analyticAt,D.left,D.conjugacy] with w hw hi he A
  have hd : slope D.ψ w = fderiv ℝ D.ψ w (0,1) :=
    (hw.differentiableAt.hasFDerivAt.comp_hasDerivAt w.2
      ((hasDerivAt_const _ w.1).prodMk (hasDerivAt_id' _))).deriv
  have hs : (X w.1,A*f w) = (A*f w) • ((0,1) : P × ℝ) + (X w.1,0) := by ext <;> simp
  unfold force
  rw [hi,hs,map_add,map_smul,smul_eq_mul,← hd,mul_assoc,he,mul_assoc]

end
end Hilbert16.Interior.Root

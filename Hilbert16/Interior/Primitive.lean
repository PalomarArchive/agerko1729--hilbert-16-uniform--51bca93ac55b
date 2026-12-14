module

public import Hilbert16.Rank.Division
public import Dulac.Flow.GermFlow

@[expose] public section

/-! # Local parameter-dependent analytic primitives and division -/

namespace Hilbert16.Interior.Root

open Dulac Set Filter Function
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {f : P × ℝ → ℝ}

theorem divide (hf : AnalyticAt ℝ f (p,0)) :
    ∃ A : P × ℝ → ℝ, AnalyticAt ℝ A (p,0) ∧
      (∀ᶠ w in 𝓝 (p,(0:ℝ)), f w = f (w.1,0) + w.2*A w) ∧
      (∀ᶠ a in 𝓝 p, HasDerivAt (fun t => f (a,t)) (A (a,0)) 0) := by
  obtain ⟨B,hB,_,h⟩ := Holonomy.difference (0,1) hf
  let k := fun w : P × ℝ => ((w.1,(0:ℝ)),w.2)
  have hk : AnalyticAt ℝ k (p,0) := (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  let A := B ∘ k
  have ha : AnalyticAt ℝ A (p,0) := hB.comp_of_eq hk rfl
  have he : ∀ᶠ w in 𝓝 (p,(0:ℝ)), f w = f (w.1,0) + w.2*A w := by
    filter_upwards [hk.continuousAt.tendsto.eventually h] with w hw
    have hv : ((w.1,(0:ℝ))+w.2 • ((0,1):P × ℝ)) = w := by ext <;> simp
    change f _ - _ = w.2*A w at hw
    dsimp only [k] at hw
    rw [hv] at hw
    linarith
  refine ⟨A,ha,he,?_⟩
  have hs : Tendsto (fun a => (a,(0:ℝ))) (𝓝 p) (𝓝 (p,0)) := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hs.eventually ha.eventually_analyticAt,hs.eventually he.eventually_nhds] with a hA he'
  have hh : HasDerivAt (fun t => f (a,0)+t*A (a,t)) (A (a,0)) 0 := by
    have ht := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0:ℝ) a).prodMk (hasDerivAt_id' _))
    exact ((((hasDerivAt_id' _).mul ht).const_add _).congr_deriv (by simp))
  exact hh.congr_of_eventuallyEq ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually he')

theorem integrate [CompleteSpace P] (hf : AnalyticAt ℝ f (p,0)) :
    ∃ A : P × ℝ → ℝ, AnalyticAt ℝ A (p,0) ∧ (∀ᶠ a in 𝓝 p, A (a,0) = 0) ∧
      ∀ᶠ w in 𝓝 (p,(0:ℝ)), HasDerivAt (fun t => A (w.1,t)) (f w) w.2 := by
  let V := fun v : P × Plane => ((1:ℝ),f (v.1,v.2.1))
  have hv : AnalyticAt ℝ V (p,0,0) :=
    analyticAt_const.prod (hf.comp_of_eq (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl)
  obtain ⟨F,U,hU,d,hd,hF⟩ := GermFlow.analytic_local hv
  let k := fun a : P => (a,((0:ℝ),(0:ℝ)))
  have hk : AnalyticAt ℝ k p := analyticAt_id.prod analyticAt_const
  have hu : ∀ᶠ a in 𝓝 p, k a ∈ U := hk.continuousAt hU
  let A := fun w : P × ℝ => (F (k w.1,w.2)).2
  have hz : (0:ℝ) ∈ Ioo (-d) d := ⟨neg_neg_of_pos hd,hd⟩
  have h₀ := ((hF _ hu.self_of_nhds).2 0 hz).1
  refine ⟨A,analyticAt_snd.comp (h₀.comp_of_eq ((hk.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl),
    hu.mono (fun a ha => congrArg Prod.snd (hF _ ha).1),?_⟩
  filter_upwards [continuousAt_fst.tendsto.eventually hu,continuousAt_snd (isOpen_Ioo.mem_nhds hz)] with w hw ht
  obtain ⟨hi,hr⟩ := hF _ hw
  let g := fun t => (F (k w.1,t)).1 - t
  have hg (t) (ht : t ∈ Ioo (-d) d) : HasDerivAt g 0 t := by
    refine (((hr t ht).2.hasFDerivAt.fst.hasDerivAt).sub (hasDerivAt_id' t)).congr_deriv ?_
    simp [V]
  have he : g w.2 = g 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t hh => (hg t hh).differentiableAt.differentiableWithinAt) (fun t hh => (hg t hh).deriv) ht hz
  have he' : (F (k w.1,w.2)).1 = w.2 := by
    have h' : g 0 = 0 := by unfold g; rw [hi]; simp [k]
    exact sub_eq_zero.mp (he.trans h')
  refine (hr _ ht).2.hasFDerivAt.snd.hasDerivAt.congr_deriv ?_
  simp [V,he']
  rfl

end
end Hilbert16.Interior.Root

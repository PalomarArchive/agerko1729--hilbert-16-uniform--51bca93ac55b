module

public import Hilbert16.Interior.RootPatches

@[expose] public section

/-!
# A single holomorphic inverse germ for the additive action

Dividing the implicit action equation by the clock value yields
two bounded arguments a = δq/ζ and b = a (log ζ − log q).
The solution v gives the physical position w = ζ exp v.
-/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

abbrev Pair := ℂ × ℂ

def constraint (x : Pair × ℂ) := Complex.exp x.2 + x.1.1*x.2 + x.1.2 - 1

structure Branch where
  r : ℝ
  pos : 0 < r
  small : r ≤ 1/100
  g : Pair → ℂ
  hol : AnalyticOnNhd ℂ g (closedBall 0 r)
  solves : ∀ x ∈ closedBall 0 r, constraint (x,g x) = 0
  near : ∀ x ∈ closedBall 0 r, ‖g x‖ ≤ 1/100 ∧ ‖Complex.exp (g x)-1‖ ≤ 1/100
  unique : ∀ x ∈ closedBall 0 r, ∀ v, ‖v‖ ≤ ‖g x‖ → constraint (x,v) = 0 → g x = v

theorem inverse : Nonempty Branch := by
  have ha : AnalyticAt ℂ constraint (0,0) := ((analyticAt_snd.cexp.add
    ((analyticAt_fst.comp analyticAt_fst).mul analyticAt_snd)).add (analyticAt_snd.comp analyticAt_fst)).sub analyticAt_const
  have hz : constraint (0,0) = 0 := by simp [constraint]
  have he : (fun v => constraint (0,v)) = fun v => Complex.exp v-1 := by ext; simp [constraint]
  have hi : ((fderiv ℂ constraint (0,0)).comp (ContinuousLinearMap.inr ℂ Pair ℂ)).IsInvertible := by
    have h := (ha.differentiableAt.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right (0:Pair) (0:ℂ))).fderiv
    change fderiv ℂ (fun v => constraint (0,v)) 0 = _ at h
    rw [← h,he]
    refine ⟨ContinuousLinearEquiv.refl ℂ ℂ,?_⟩
    have hd := ((Complex.hasDerivAt_exp 0).sub_const 1).hasFDerivAt.fderiv
    rw [hd]
    ext; simp
  have hc : ContDiffAt ℂ ⊤ constraint (0,0) := ha.contDiffAt
  let g := hc.implicitFunction top_ne_bot hi
  have hg : AnalyticAt ℂ g 0 := (hc.contDiffAt_implicitFunction top_ne_bot hi).analyticAt
  have ho : g 0 = 0 := hc.implicitFunction_apply_self top_ne_bot hi
  have hh : ∀ᶠ z : Pair × ℂ in 𝓝 (0,0), constraint z = 0 ↔ g z.1 = z.2 := by
    simpa only [hz] using hc.eventually_apply_eq_iff_implicitFunction top_ne_bot hi
  obtain ⟨s,hs,hS⟩ := nhds_basis_closedBall.mem_iff.mp hh
  have hb : ∀ᶠ x in 𝓝 (0 : Pair), ‖g x‖ ≤ min s (1/100) :=
    hg.continuousAt.norm.tendsto.eventually_le_const (by simp [ho,hs])
  have hd : ∀ᶠ x in 𝓝 (0 : Pair), ‖Complex.exp (g x)-1‖ ≤ 1/100 :=
    (hg.cexp.sub analyticAt_const).continuousAt.norm.tendsto.eventually_le_const (by simp [ho])
  obtain ⟨t,ht,hT⟩ := nhds_basis_closedBall.mem_iff.mp (hg.eventually_analyticAt.and (hb.and hd))
  let r := min t (min s (1/100))
  have hw x (hx : x ∈ closedBall 0 r) := hT (closedBall_subset_closedBall (min_le_left _ _) hx)
  have hV x (hx : x ∈ closedBall 0 r) v (hv : ‖v‖ ≤ ‖g x‖) : constraint (x,v) = 0 ↔ g x = v := by
    apply hS
    change (x,v) ∈ closedBall 0 s
    rw [mem_closedBall_zero_iff,Prod.norm_def]
    exact max_le ((mem_closedBall_zero_iff.mp hx).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hv.trans ((hw x hx).2.1.trans (min_le_left _ _)))
  exact ⟨⟨r,lt_min ht (lt_min hs (by norm_num)),(min_le_right _ _).trans (min_le_right _ _),g,fun _ h => (hw _ h).1,
    fun _ h => (hV _ h _ le_rfl).mpr rfl,fun _ h => ⟨(hw _ h).2.1.trans (min_le_right _ _),(hw _ h).2.2⟩,
    fun _ h _ k => (hV _ h _ k).mp⟩⟩

def principal : Branch := inverse.some

theorem Branch.inner (B : Branch) {x : Pair} (h : x ∈ closedBall 0 B.r) (hb : x.2 = 0) : B.g x = 0 :=
  B.unique x h 0 (by simp) (by simp [constraint,hb])

open scoped ComplexConjugate in
theorem Branch.real (B : Branch) {x : Pair} (h : x ∈ closedBall 0 B.r)
    (ha : x.1.im = 0) (hb : x.2.im = 0) : (B.g x).im = 0 := by
  have he := congrArg (starRingEnd ℂ) (B.solves x h)
  have hf : constraint (x,conj (B.g x)) = 0 := by
    simpa [constraint,Complex.exp_conj,Complex.conj_eq_iff_im.mpr ha,Complex.conj_eq_iff_im.mpr hb] using he
  exact Complex.conj_eq_iff_im.mp (B.unique _ h _ (by simp) hf).symm

end Hilbert16.Interior.Contour


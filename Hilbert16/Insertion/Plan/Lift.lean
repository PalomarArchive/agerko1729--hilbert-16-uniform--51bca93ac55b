module

public import Hilbert16.Insertion.Plan.Kernel

@[expose] public section

/-! # Lifting prescribed old inputs and new equations through a regular change -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}

namespace Surface
variable {s : u.Surface} {t : v.Surface} {r : w.Surface}
namespace Inherits
variable (a : s.Inherits t g)
abbrev drop := a.project.proj.drop

def upward (y : Y.points) (j : X.points →L[ℝ] Y.points) : u.W.Inputs × a.More →L[ℝ] v.W.Inputs :=
  let k := (fderiv ℝ s.F (u.p (g y))).prodMap (ContinuousLinearMap.id ℝ a.More)
  let n := (t.normal y).comp (a.rows.symm.toContinuousLinearMap.comp k)
  let c := ContinuousLinearMap.fst ℝ u.W.Inputs a.More - a.drop.comp n
  (fderiv ℝ v.p y).comp (j.comp ((recoverD u).comp c)) + n

lemma drop_tangent (hg : Tendsto g Y.box.ranges X.box.ranges)
    (hd : ∀ᶠ y in Y.box.ranges,DifferentiableAt ℝ g y) :
    ∀ᶠ y in Y.box.ranges,∀ d,a.drop (fderiv ℝ v.p y d) = fderiv ℝ u.p (g y) (fderiv ℝ g y d) := by
  filter_upwards [eventually_bind.mp a.project.square,hg.eventually (u.trace.analytic.filter_mono X.box.ranges_le_nearby),
    v.trace.analytic.filter_mono Y.box.ranges_le_nearby,hd] with y he hu hv hd d
  have h := EventuallyEq.fderiv_eq (𝕜:=ℝ) he
  rw [fderiv_comp y a.project.proj.drop.differentiableAt hv.differentiableAt,a.project.proj.drop.fderiv,
    fderiv_comp y hu.differentiableAt hd] at h
  exact congrArg (fun k : Y.points →L[ℝ] u.W.Inputs => k d) h

theorem upward_spec (hg : Tendsto g Y.box.ranges X.box.ranges)
    (hd : ∀ᶠ y in Y.box.ranges,DifferentiableAt ℝ g y) :
    ∀ᶠ y in Y.box.ranges,∀ j : X.points →L[ℝ] Y.points, RightInverse j (fderiv ℝ g y) → ∀ x,
      a.drop (a.upward y j x) = x.1 ∧
        a.rows (fderiv ℝ t.F (v.p y) (a.upward y j x)) = (fderiv ℝ s.F (u.p (g y)) x.1,x.2) := by
  filter_upwards [a.drop_tangent hg hd,a.project.square.filter_mono Y.box.ranges_le_nearby,
    hg.eventually s.kernel,t.tangent,t.flat,v.goes.eventually t.core.analytic,(u.goes.comp hg).eventually s.core.analytic]
    with y hy he hk ht hf ha hb j hj x
  let A := fderiv ℝ s.F (u.p (g y))
  let e := a.rows.symm (A x.1,x.2)
  let n := t.normal y e
  let c := x.1 - a.drop n
  have h₀ : fderiv ℝ t.F (v.p y) n = e := (ht e).2
  have h₁ : a.rows e = (A x.1,x.2) := a.rows.apply_symm_apply _
  have h₂ : a.drop (v.p y) = u.p (g y) := he
  have h₃ : A (a.drop n) = A x.1 := by
    have hh := a.prior_diff ha.differentiableAt (by change DifferentiableAt ℝ s.F (a.drop (v.p y)); rw [h₂]; exact hb.differentiableAt) n
    rw [h₀,show a.project.proj.drop (v.p y) = u.p (g y) from h₂] at hh
    exact hh.symm.trans (congrArg Prod.fst h₁)
  have hc : A c = 0 := by rw [show c = _-_ from rfl,map_sub,h₃,sub_self]
  have hl : a.upward y j x = fderiv ℝ v.p y (j (recoverD u c)) + n := rfl
  rw [hl,map_add,hy,hj,hk _ hc,map_add,hf,h₀,zero_add,h₁]
  exact ⟨sub_add_cancel _ _,rfl⟩

end Inherits
end Surface
end View
end Hilbert16.Insertion


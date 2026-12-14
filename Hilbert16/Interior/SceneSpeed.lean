module

public import Hilbert16.Interior.SceneLog
public import Hilbert16.Interior.RootAction

@[expose] public section

/-! # Chain rules for moving scalar charts and increasing clocks -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac

variable {α Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {t z : Point α → ℝ} {x : Point α} {v : Plane}

def Smooth (f : Point α → ℝ) (x : Point α) := DifferentiableAt ℝ (fun y => f (x.1,y)) x.2

theorem Smooth.deriv (ht : Smooth t x) (v : Plane) :
    HasDerivAt (fun s => t (x.1,path x.2 v s)) (speed t x v) 0 :=
  ht.hasFDerivAt.comp_hasDerivAt_of_eq _ (path_deriv _ _) (path_zero ..).symm

theorem Smooth.change {f : α → ℝ → ℝ} {s : ℝ} (ht : Smooth t x) (hd : HasDerivAt (f x.1) s (t x)) :
    speed (fun w => f w.1 (t w)) x v = s*speed t x v := by
  refine speed_of_path (hd.differentiableAt.comp x.2 (f := fun y => t (x.1,y)) ht) ?_
  exact hd.comp_of_eq _ (ht.deriv v) (by rw [path_zero])

theorem Smooth.move {f : α → ℝ → Q} {u : Q × ℝ → ℝ} {r : Q}
    (ht : Smooth t x) (hz : Smooth z x) (hd : HasDerivAt (f x.1) r (t x))
    (hu : DifferentiableAt ℝ u (f x.1 (t x),z x)) :
    speed (fun w => u (f w.1 (t w),z w)) x v =
      fderiv ℝ u (f x.1 (t x),z x) (speed t x v • r,speed z x v) := by
  refine speed_of_path (hu.comp x.2 (f := fun y => (f x.1 (t (x.1,y)),z (x.1,y))) ((hd.differentiableAt.comp x.2 (f := fun y => t (x.1,y)) ht).prodMk hz)) ?_
  have h := (hd.scomp_of_eq _ (ht.deriv v) (by rw [path_zero])).prodMk (hz.deriv v)
  exact hu.hasFDerivAt.comp_hasDerivAt_of_eq _ h (by simp only [path_zero])

theorem change_cross {f : Q × ℝ → ℝ} {p : Q} {y : ℝ} (D : Root.Change f p y) :
    ∀ᶠ w in 𝓝 (p,y), fderiv ℝ D.ψ w (0,1) ≠ 0 := by
  have h := D.root.self_of_nhds.2.2.2
  rw [D.initial] at h
  have he : Root.slope D.ψ (p,y) = fderiv ℝ D.ψ (p,y) (0,1) :=
    (D.hψ.differentiableAt.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y p).prodMk (hasDerivAt_id' y))).deriv
  have ht : ContinuousAt (fun w => fderiv ℝ D.ψ w (0,1)) (p,y) :=
    D.hψ.fderiv.continuousAt.clm_apply continuousAt_const
  exact ht.eventually_ne (by rw [← he,h]; exact one_ne_zero)

theorem change_anchor {f : Q × ℝ → ℝ} {p : Q} {y : ℝ} (D : Root.Change f p y) : D.ψ (p,y) = 0 := by
  simpa only [D.initial] using D.root.self_of_nhds.2.2.1

end Hilbert16.Interior.Scene

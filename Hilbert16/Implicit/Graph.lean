module

public import Hilbert16.Implicit.Inversion
public import Hilbert16.Continuation.Sheet

@[expose] public section

/-!
# Implicit differentiation across neighbouring determinations (§6.30)

Graph coordinates can be arbitrarily large. The loss estimates
only involve the root, the independent Jacobian jets evaluated
on the graph and the inverse state Jacobian.
-/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit
variable {ι : Type*}
variable {P E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {l : Filter ι} {U : ι → ℝ} {a : ℝ} {x y : ι → P} {k : ℕ}
  {s t : P → E} {K L : P × E → E}

def graph (s : P → E) (p : P) := (p,s p)

theorem NearDiff.graph (hs : NearDiff l x s) :
    NearDiff l x (graph s) ∧
      NearEq l x (fun p => (ContinuousLinearMap.id ℝ P).prod (fderiv ℝ s p)) (fderiv ℝ (graph s)) :=
  NearDiff.has (hs.mono fun _ hi => hi.mono fun p hp => (hasFDerivAt_id p).prodMk hp.hasFDerivAt)

theorem Jets.graph {b c : P × E → F}
    (hb : Jets l U a (Implicit.graph s ∘ x) (Implicit.graph t ∘ y) k b c)
    (hs : Jets l U a x y k s t) (hU : Tendsto U l atTop) :
    Jets l U a x y k (b ∘ graph s) (c ∘ graph t) := by
  cases k with
  | zero => exact hb
  | succ k =>
    obtain ⟨h₁,e₁⟩ := hs.2.1.graph
    obtain ⟨h₂,e₂⟩ := hs.2.2.1.graph
    exact hb.comp_succ h₁ h₂
      (((const hU (ContinuousLinearMap.id ℝ P)).clmProd hs.2.2.2 hU).congr e₁ e₂) hU

/-- The equation and the first derivative are required only in a
neighbourhood of the selected point. -/
structure RegularAt (K : P × E → E) (s : P → E) (p : P) : Prop where
  eqn : ∀ᶠ q in 𝓝 p, K (q,s q) = 0
  root : DifferentiableAt ℝ s p
  field : DifferentiableAt ℝ K (p,s p)
  invertible : IsUnit (ds K (p,s p))

variable {p : P}

theorem RegularAt.equation (H : RegularAt K s p) (v : P) :
    dp K (p,s p) v + ds K (p,s p) (fderiv ℝ s p v) = 0 := by
  have hd := H.field.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk H.root.hasFDerivAt)
  have he : (fun _ => (0:E)) =ᶠ[𝓝 p] K ∘ graph s := H.eqn.mono fun q hq => hq.symm
  have h := congrArg (fun D : P →L[ℝ] E => D v)
    ((hd.congr_of_eventuallyEq he).unique (hasFDerivAt_const (0:E) p))
  change fderiv ℝ K (p,s p) (v,fderiv ℝ s p v) = 0 at h
  rw [show (v,fderiv ℝ s p v) = (v,0) + (0,fderiv ℝ s p v) by simp,map_add] at h
  exact h

theorem RegularAt.derivative (H : RegularAt K s p) :
    HasFDerivAt s (-(Ring.inverse (ds K (p,s p))).comp (dp K (p,s p))) p := by
  refine H.root.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hi := congrArg (fun A : E →L[ℝ] E => A (fderiv ℝ s p v))
    (Ring.inverse_mul_cancel _ H.invertible)
  change Ring.inverse (ds K (p,s p)) (ds K (p,s p) (fderiv ℝ s p v)) = fderiv ℝ s p v at hi
  rw [eq_neg_of_add_eq_zero_right (H.equation v),map_neg] at hi
  exact hi.symm

structure RegularAlong (l : Filter ι) (U : ι → ℝ) (x : ι → P) (K : P × E → E)
    (s : P → E) : Prop where
  regular : ∀ᶠ i in l, ∀ᶠ p in 𝓝 (x i), RegularAt K s p
  loss : Rate l U 0 (Ring.inverse ∘ ds K ∘ graph s ∘ x)

theorem RegularAlong.unit (h : RegularAlong l U x K s) :
    ∀ᶠ i in l, IsUnit (ds K (x i,s (x i))) :=
  h.regular.mono fun _ hi => hi.self_of_nhds.invertible

variable [CompleteSpace E]

/-- A comparison of the equation derivatives at the two selected points
and of the two values of the roots propagates to one higher order. -/
theorem Jets.implicit (hU : Tendsto U l atTop)
    (hs : RegularAlong l U x K s) (ht : RegularAlong l U y L t)
    (h₀ : Compared l U a (s ∘ x) (t ∘ y))
    (hK : Jets l U a (Implicit.graph s ∘ x) (Implicit.graph t ∘ y) k (fderiv ℝ K) (fderiv ℝ L)) :
    Jets l U a x y (k+1) s t := by
  have step (n : ℕ) (h : Jets l U a x y n s t)
      (hK : Jets l U a (Implicit.graph s ∘ x) (Implicit.graph t ∘ y) n (fderiv ℝ K) (fderiv ℝ L)) :
      Jets l U a x y (n+1) s t := by
    have hd := hK.graph h hU
    have hi := hd.clmComp (const hU (ContinuousLinearMap.inr ℝ P E)) hU
    have hj := hd.clmComp (const hU (ContinuousLinearMap.inl ℝ P E)) hU
    have ha := hi.inverse hU hs.unit ht.unit hs.loss ht.loss
    exact construct h₀ (hs.regular.mono fun _ hi => hi.mono fun _ h => h.derivative)
      (ht.regular.mono fun _ hi => hi.mono fun _ h => h.derivative) ((ha.clmComp hj hU).neg hU)
  induction k with
  | zero => exact step 0 h₀ hK
  | succ k ih => exact step (k+1) (ih hK.lower) hK

end Hilbert16.Implicit

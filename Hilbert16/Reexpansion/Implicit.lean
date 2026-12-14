module

public import Hilbert16.Reexpansion.Operations
public import Hilbert16.Implicit.Graph

@[expose] public section

/-!
# Implicit jet comparisons (§§8.26, 8.31)

The bounds on the undifferentiated inverse refer to
the two solved Jacobians. The graph values and the
equation jets are compared at their respective points.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {ι : Type*} {l : Filter ι} {D : Floor l}
variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x y : ι → X} {k : ℕ}

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {f g : ι → X → R}

private theorem inverse_derivative (hf : Near l x f) (hu : ∀ᶠ i in l, IsUnit (f i (x i))) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i),
      HasFDerivAt (Ring.inverse ∘ f i)
        ((-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (f i z)) (Ring.inverse (f i z))).comp
          (fderiv ℝ (f i) z)) z := by
  filter_upwards [hf,hu] with i hi hu
  have hc : ContinuousAt (f i) (x i) := hi.self_of_nhds.continuousAt
  filter_upwards [hi,hc.eventually (Units.isOpen.eventually_mem hu)] with z hd hunit
  have hj : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (f i z)) (Ring.inverse (f i z))) (f i z) := by
    obtain ⟨v,hv⟩ := hunit
    rw [← hv,Ring.inverse_unit]
    exact hasFDerivAt_ringInverse v
  exact hj.comp z hd.hasFDerivAt

theorem Jets.inverse (h : Jets D x y k f g)
    (hu : ∀ᶠ i in l, IsUnit (f i (x i))) (hv : ∀ᶠ i in l, IsUnit (g i (y i)))
    (hr : D.Moderate (Ring.inverse ∘ read f x)) (hs : D.Moderate (Ring.inverse ∘ read g y)) :
    Jets D x y k (fun i => Ring.inverse ∘ f i) (fun i => Ring.inverse ∘ g i) := by
  induction k with
  | zero => exact h.value.inverse hu hv hr hs
  | succ k ih =>
    have hi := ih h.lower
    have hm := (hi.bilin hi (ContinuousLinearMap.mulLeftRight ℝ R)).neg
    exact construct hi.value (inverse_derivative h.2.1 hu) (inverse_derivative h.2.2.1 hv)
      (hm.clmComp h.2.2.2)

end

variable {s t : ι → X → E} {K L : ι → X × E → E}

abbrev graph (s : ι → X → E) := fun i => Implicit.graph (s i)

theorem Near.graph (hs : Near l x s) : Near l x (graph s) ∧
    Agrees l x (fun i p => (ContinuousLinearMap.id ℝ X).prod (derivative s i p)) (derivative (graph s)) :=
  Near.has (hs.mono fun _ hi => hi.mono fun p hp => (hasFDerivAt_id p).prodMk hp.hasFDerivAt)

theorem Jets.graph {b c : ι → X × E → F}
    (hb : Jets D (read (Reexpansion.graph s) x) (read (Reexpansion.graph t) y) k b c)
    (hs : Jets D x y k s t) :
    Jets D x y k (compose b (Reexpansion.graph s)) (compose c (Reexpansion.graph t)) := by
  cases k with
  | zero => exact hb
  | succ k =>
    obtain ⟨h₁,e₁⟩ := hs.2.1.graph
    obtain ⟨h₂,e₂⟩ := hs.2.2.1.graph
    exact hb.comp_succ h₁ h₂ (((const (ContinuousLinearMap.id ℝ X)).clmProd hs.2.2.2).congr e₁ e₂)

structure Solved (D : Floor l) (x : ι → X) (K : ι → X × E → E) (s : ι → X → E) : Prop where
  regular : ∀ᶠ i in l, ∀ᶠ p in 𝓝 (x i), Implicit.RegularAt (K i) (s i) p
  loss : D.Moderate (fun i => Ring.inverse (ds (K i) (x i,s i (x i))))

theorem Solved.unit (h : Solved D x K s) : ∀ᶠ i in l, IsUnit (ds (K i) (x i,s i (x i))) :=
  h.regular.mono fun _ hi => hi.self_of_nhds.invertible

theorem Jets.implicit [CompleteSpace E] (hs : Solved D x K s) (ht : Solved D y L t)
    (h₀ : Compared D (read s x) (read t y))
    (hK : Jets D (read (Reexpansion.graph s) x) (read (Reexpansion.graph t) y) k
      (derivative K) (derivative L)) : Jets D x y (k+1) s t := by
  have step (n : ℕ) (h : Jets D x y n s t)
      (hK : Jets D (read (Reexpansion.graph s) x) (read (Reexpansion.graph t) y) n
        (derivative K) (derivative L)) : Jets D x y (n+1) s t := by
    have hd := hK.graph h
    have hi := hd.clmComp (const (ContinuousLinearMap.inr ℝ X E))
    have hj := hd.clmComp (const (ContinuousLinearMap.inl ℝ X E))
    have ha := hi.inverse hs.unit ht.unit hs.loss ht.loss
    exact construct h₀ (hs.regular.mono fun _ hi => hi.mono fun _ h => h.derivative)
      (ht.regular.mono fun _ hi => hi.mono fun _ h => h.derivative) (ha.clmComp hj).neg
  induction k with
  | zero => exact step 0 h₀ hK
  | succ k ih => exact step (k+1) (ih hK.lower) hK

end Hilbert16.Reexpansion

module

public import Hilbert16.Reexpansion.Implicit

@[expose] public section

/-! Comparison at a given exponential rate, with the index
of the local holomorphic representative held fixed throughout
differentiation. The derivative recursion is the same as for
power comparisons in section 8. -/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit.Indexed
open Reexpansion (read derivative compose Near Agrees)

variable {ι : Type*} {l : Filter ι}
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Budget (l : Filter ι) where
  U : ι → ℝ
  large : Tendsto U l atTop
  a : ℝ

def Jets (D : Budget l) (x y : ι → X) (k : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f g : ι → X → Y) : Prop :=
  match k with
  | 0 => Implicit.Compared l D.U D.a (read f x) (read g y)
  | k+1 => Implicit.Compared l D.U D.a (read f x) (read g y) ∧ Near l x f ∧ Near l y g ∧
      Jets D x y k (derivative f) (derivative g)

variable {D : Budget l} {x y : ι → X} {k : ℕ}
  {f g h j : ι → X → E}


namespace Jets

theorem value (h : Jets D x y k f g) : Implicit.Compared l D.U D.a (read f x) (read g y) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem lower (h : Jets D x y (k+1) f g) : Jets D x y k f g := by
  induction k generalizing E with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2⟩

theorem congr (hf : Jets D x y k f g) (he : Agrees l x f h) (he' : Agrees l y g j) :
    Jets D x y k h j := by
  induction k generalizing E with
  | zero => exact hf.value.congr (he.mono fun _ hi => hi.eq_of_nhds) (he'.mono fun _ hi => hi.eq_of_nhds)
  | succ k ih =>
    exact ⟨hf.1.congr (he.mono fun _ hi => hi.eq_of_nhds) (he'.mono fun _ hi => hi.eq_of_nhds),
      hf.2.1.congr he,hf.2.2.1.congr he',ih hf.2.2.2 he.deriv he'.deriv⟩

theorem construct {df dg : ι → X → X →L[ℝ] E} (h : Implicit.Compared l D.U D.a (read f x) (read g y))
    (hf : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt (f i) (df i z) z)
    (hg : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (y i), HasFDerivAt (g i) (dg i z) z)
    (hd : Jets D x y k df dg) : Jets D x y (k+1) f g :=
  ⟨h,(Reexpansion.Near.has hf).1,(Reexpansion.Near.has hg).1,hd.congr (Reexpansion.Near.has hf).2 (Reexpansion.Near.has hg).2⟩

theorem const (c : E) : Jets D x y k (fun _ _ => c) (fun _ _ => c) := by
  induction k generalizing E with
  | zero => exact Implicit.Compared.const D.large c
  | succ k ih =>
    exact construct (Implicit.Compared.const D.large c)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => hasFDerivAt_const c z)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => hasFDerivAt_const c z)
      (ih 0)

end Jets
end Hilbert16.Implicit.Indexed

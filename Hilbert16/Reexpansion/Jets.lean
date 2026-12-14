module

public import Hilbert16.Reexpansion.Control
public import Hilbert16.Implicit.Inversion

@[expose] public section

/-!
# Comparison of jets of varying formulas

Each formula is differentiated with the index held fixed.
It can depend on the Taylor depth or on the chosen member of
a lower family. The growth and error bounds are simultaneous
on the depth and anchor filter.
-/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Reexpansion
open Elimination

variable {ι : Type*} {l : Filter ι}
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev read (f : ι → X → E) (x : ι → X) := fun i => f i (x i)
abbrev derivative (f : ι → X → E) := fun i => fderiv ℝ (f i)
abbrev compose (g : ι → E → F) (f : ι → X → E) := fun i => g i ∘ f i

def Near (l : Filter ι) (x : ι → X) (f : ι → X → E) : Prop :=
  ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), DifferentiableAt ℝ (f i) z

def Agrees (l : Filter ι) (x : ι → X) (f g : ι → X → E) : Prop :=
  ∀ᶠ i in l, f i =ᶠ[𝓝 (x i)] g i

def Jets (D : Floor l) (x y : ι → X) (k : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f g : ι → X → Y) : Prop :=
  match k with
  | 0 => Compared D (read f x) (read g y)
  | k+1 => Compared D (read f x) (read g y) ∧ Near l x f ∧ Near l y g ∧
      Jets D x y k (derivative f) (derivative g)

variable {D : Floor l} {x y : ι → X} {k : ℕ}
  {f g h j : ι → X → E}

theorem Agrees.deriv (he : Agrees l x f g) : Agrees l x (derivative f) (derivative g) := by
  filter_upwards [he] with i hi
  filter_upwards [eventually_eventually_nhds.mpr hi] with z hz
  exact Filter.EventuallyEq.fderiv_eq hz

theorem Near.congr (h : Near l x f) (he : Agrees l x f g) : Near l x g := by
  filter_upwards [h,he] with i hi he
  filter_upwards [hi,eventually_eventually_nhds.mpr he] with z hz he
  exact hz.congr_of_eventuallyEq (Filter.EventuallyEq.symm he)

theorem Near.has {df : ι → X → X →L[ℝ] E}
    (h : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt (f i) (df i z) z) :
    Near l x f ∧ Agrees l x df (derivative f) :=
  ⟨h.mono fun _ hi => hi.mono fun _ hz => hz.differentiableAt,
    h.mono fun _ hi => hi.mono fun _ hz => hz.fderiv.symm⟩

namespace Jets

theorem value (h : Jets D x y k f g) : Compared D (read f x) (read g y) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem symm (h : Jets D x y k f g) : Jets D y x k g f := by
  induction k generalizing E with
  | zero => exact h.value.symm
  | succ k ih => exact ⟨h.1.symm,h.2.2.1,h.2.1,ih h.2.2.2⟩

theorem trans {z : ι → X} (h₁ : Jets D x y k f g) (h₂ : Jets D y z k g h) : Jets D x z k f h := by
  induction k generalizing E with
  | zero => exact h₁.value.trans h₂.value
  | succ k ih => exact ⟨h₁.1.trans h₂.1,h₁.2.1,h₂.2.2.1,ih h₁.2.2.2 h₂.2.2.2⟩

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

theorem construct {df dg : ι → X → X →L[ℝ] E} (h : Compared D (read f x) (read g y))
    (hf : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt (f i) (df i z) z)
    (hg : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (y i), HasFDerivAt (g i) (dg i z) z)
    (hd : Jets D x y k df dg) : Jets D x y (k+1) f g :=
  ⟨h,(Near.has hf).1,(Near.has hg).1,hd.congr (Near.has hf).2 (Near.has hg).2⟩

theorem const (c : E) : Jets D x y k (fun _ _ => c) (fun _ _ => c) := by
  induction k generalizing E with
  | zero => exact Compared.const c
  | succ k ih =>
    exact construct (Compared.const c)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => hasFDerivAt_const c z)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => hasFDerivAt_const c z)
      (ih 0)

end Jets
end Hilbert16.Reexpansion

module

public import Hilbert16.Implicit.Compare
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

/-!
# Comparison through a finite jet order

Only derivatives through the requested order are used. The two
functions may be evaluated at different points, for instance
at roots of neighbouring equations.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Implicit

variable {ι : Type*}
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def NearDiff (l : Filter ι) (x : ι → X) (f : X → E) : Prop :=
  ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), DifferentiableAt ℝ f z

def NearEq (l : Filter ι) (x : ι → X) (f g : X → E) : Prop :=
  ∀ᶠ i in l, f =ᶠ[𝓝 (x i)] g

def Jets (l : Filter ι) (U : ι → ℝ) (a : ℝ) (x y : ι → X) (n : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f g : X → Y) : Prop :=
  match n with
  | 0 => Compared l U a (f ∘ x) (g ∘ y)
  | k+1 => Compared l U a (f ∘ x) (g ∘ y) ∧ NearDiff l x f ∧ NearDiff l y g ∧
      Jets l U a x y k (fderiv ℝ f) (fderiv ℝ g)

variable {l : Filter ι} {U : ι → ℝ} {a : ℝ} {x y : ι → X} {k : ℕ}
  {f g h j : X → E} {u v : X → F}

omit [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem NearEq.symm (h : NearEq l x f g) : NearEq l x g f := h.mono fun _ hi => hi.symm

theorem NearEq.deriv (h : NearEq l x f g) : NearEq l x (fderiv ℝ f) (fderiv ℝ g) := by
  filter_upwards [h] with i hi
  filter_upwards [eventually_eventually_nhds.mpr hi] with z hz
  exact Filter.EventuallyEq.fderiv_eq hz

theorem NearDiff.congr (h : NearDiff l x f) (he : NearEq l x f g) : NearDiff l x g := by
  filter_upwards [h,he] with i hi he
  filter_upwards [hi,eventually_eventually_nhds.mpr he] with z hz he
  exact hz.congr_of_eventuallyEq (Filter.EventuallyEq.symm he)

theorem NearDiff.has {df : X → X →L[ℝ] E}
    (h : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt f (df z) z) :
    NearDiff l x f ∧ NearEq l x df (fderiv ℝ f) :=
  ⟨h.mono fun _ hi => hi.mono fun _ hz => hz.differentiableAt,
    h.mono fun _ hi => hi.mono fun _ hz => hz.fderiv.symm⟩

namespace Jets

theorem value (h : Jets l U a x y k f g) : Compared l U a (f ∘ x) (g ∘ y) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem lower (h : Jets l U a x y (k+1) f g) : Jets l U a x y k f g := by
  induction k generalizing E with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2⟩

theorem congr (hf : Jets l U a x y k f g) (he : NearEq l x f h) (he' : NearEq l y g j) :
    Jets l U a x y k h j := by
  induction k generalizing E with
  | zero =>
    exact hf.value.congr (he.mono fun _ hi => hi.eq_of_nhds) (he'.mono fun _ hi => hi.eq_of_nhds)
  | succ k ih =>
    exact ⟨hf.1.congr (he.mono fun _ hi => hi.eq_of_nhds) (he'.mono fun _ hi => hi.eq_of_nhds),
      hf.2.1.congr he,hf.2.2.1.congr he',ih hf.2.2.2 he.deriv he'.deriv⟩

theorem construct {df dg : X → X →L[ℝ] E} (h : Compared l U a (f ∘ x) (g ∘ y))
    (hf : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt f (df z) z)
    (hg : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (y i), HasFDerivAt g (dg z) z)
    (hd : Jets l U a x y k df dg) : Jets l U a x y (k+1) f g :=
  ⟨h,(NearDiff.has hf).1,(NearDiff.has hg).1,hd.congr (NearDiff.has hf).2 (NearDiff.has hg).2⟩

theorem const (hU : Tendsto U l atTop) (c : E) : Jets l U a x y k (fun _ => c) (fun _ => c) := by
  induction k generalizing E with
  | zero => exact Compared.const hU c
  | succ k ih =>
    exact construct (Compared.const hU c)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => hasFDerivAt_const c z)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => hasFDerivAt_const c z)
      (ih 0)

theorem add (hf : Jets l U a x y k f g) (hh : Jets l U a x y k h j) (hU : Tendsto U l atTop) :
    Jets l U a x y k (fun z => f z + h z) (fun z => g z + j z) := by
  induction k generalizing E with
  | zero => exact hf.value.add hh.value hU
  | succ k ih =>
    refine construct (hf.1.add hh.1 hU) ?_ ?_ (ih hf.2.2.2 hh.2.2.2)
    · filter_upwards [hf.2.1, hh.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z h₁ h₂
      exact h₁.hasFDerivAt.add h₂.hasFDerivAt
    · filter_upwards [hf.2.2.1, hh.2.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z h₁ h₂
      exact h₁.hasFDerivAt.add h₂.hasFDerivAt

theorem linear (hf : Jets l U a x y k f g) (hU : Tendsto U l atTop) (L : E →L[ℝ] F) :
    Jets l U a x y k (fun z => L (f z)) (fun z => L (g z)) := by
  induction k generalizing E F with
  | zero => exact hf.value.linear hU L
  | succ k ih =>
    refine construct (hf.1.linear hU L) ?_ ?_ (ih hf.2.2.2 (ContinuousLinearMap.compL ℝ X E F L))
    · exact hf.2.1.mono fun i hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt
    · exact hf.2.2.1.mono fun i hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt

end Jets
end Hilbert16.Implicit

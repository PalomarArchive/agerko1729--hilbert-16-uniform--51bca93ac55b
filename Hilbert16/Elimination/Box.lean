module

public import Hilbert16.Elimination.Drop
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Independent coordinates of an elimination chart

The ambient state keeps a nontrivial block of free coordinates.
The ranks of only the bounded ordinary coordinates enter the
induction. Comparisons can be made relative to any filter that
contains the sequence of free inputs eventually.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination

structure Box where
  X : Type
  Y : Type
  [groupX : NormedAddCommGroup X]
  [spaceX : NormedSpace ℝ X]
  [finiteX : FiniteDimensional ℝ X]
  [freeX : Nontrivial X]
  [groupY : NormedAddCommGroup Y]
  [spaceY : NormedSpace ℝ Y]
  [finiteY : FiniteDimensional ℝ Y]
  free : Filter X
  x : ℕ → X
  y : ℕ → Y
  b : Y
  hx : Tendsto x atTop free
  hy : Tendsto y atTop (𝓝 b)

attribute [instance] Box.groupX Box.spaceX Box.finiteX Box.freeX Box.groupY Box.spaceY Box.finiteY

namespace Box
variable (B : Box)

abbrev Scalar := B.X × B.Y → ℝ

def dim := Module.finrank ℝ B.Y

def atHit (i : ℕ) := (B.x i,B.y i)

def ranges := B.free ×ˢ 𝓝 B.b

theorem hits : Tendsto B.atHit atTop B.ranges := B.hx.prodMk B.hy

abbrev sub (σ : ℕ → ℕ) (h : StrictMono σ) : Box :=
  { B with x := B.x ∘ σ, y := B.y ∘ σ, hx := B.hx.comp h.tendsto_atTop, hy := B.hy.comp h.tendsto_atTop }

/-- The forbidden event for a scalar equation on this chart. -/
def Isolated (F : B.Scalar) : Prop := ∀ᶠ i in atTop, B.atHit i ∈ isolatedZeros F

def Identical (F : B.Scalar) : Prop := ∀ᶠ i in atTop, F =ᶠ[𝓝 (B.atHit i)] 0

def SameZeros (F G : B.Scalar) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ q in 𝓝 (B.atHit i), F q = 0 ↔ G q = 0

variable {B} {F G : B.Scalar}

theorem Isolated.sub (h : B.Isolated F) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    (B.sub σ hσ).Isolated F := hσ.tendsto_atTop.eventually h

theorem Isolated.transfer (h : B.Isolated F) (h' : B.SameZeros F G) : B.Isolated G := by
  filter_upwards [h,h'] with i hi he
  exact ⟨he.self_of_nhds.mp hi.1,(hi.2.and he).mono fun _ hj hg => hj.1 (hj.2.mpr hg)⟩

theorem Identical.not_isolated (h : B.Identical F) : ¬ B.Isolated F := by
  intro hi
  obtain ⟨i,hz,hh⟩ := (h.and hi).exists
  have h₀ : ∀ᶠ w in 𝓝[≠] (B.atHit i), w = B.atHit i :=
    ((hh.2.and hz).mono fun _ hw => hw.1 hw.2).filter_mono nhdsWithin_le_nhds
  obtain ⟨_,he,hn⟩ := (h₀.and self_mem_nhdsWithin).exists
  exact hn he

end Box

/-- Independent ordinary directional jet. -/
def axial {E : Type} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (k : ℕ) (v b : E) :=
  iteratedDeriv k (fun z : ℝ => f (b + z • v)) 0

@[simp] theorem axial_zero {E : Type} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (v b : E) :
    axial f 0 v b = f b := by simp [axial]

namespace Box
variable (B : Box)

/-- Joint convergence to the jets of an analytic ordinary germ. -/
structure Limits (F : B.Scalar) (g : B.Y → ℝ) : Prop where
  analytic : ∀ᶠ q in B.ranges, AnalyticAt ℝ F q
  ordinary : AnalyticAt ℝ g B.b
  jets : ∀ k v, Tendsto (fun q => axial (fun y => F (q.1,y)) k v q.2) B.ranges
    (𝓝 (axial g k v B.b))

variable {B} {F : B.Scalar} {g : B.Y → ℝ}

theorem Limits.values (h : B.Limits F g) : Tendsto F B.ranges (𝓝 (g B.b)) := by
  simpa only [axial_zero,Prod.mk.eta] using h.jets 0 0

theorem Limits.zero (h : B.Limits F g) (he : B.Isolated F) : g B.b = 0 :=
  tendsto_nhds_unique (h.values.comp B.hits)
    (tendsto_const_nhds.congr' (he.mono fun _ hi => hi.1.symm))

end Box
end Hilbert16.Elimination

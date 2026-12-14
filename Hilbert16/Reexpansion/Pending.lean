module

public import Hilbert16.Reexpansion.MonomialQuotient

@[expose] public section

/-!
# The real reference map before the width is specified

A finite negligible tree has at most one terminal monomial.
The ordinary map receives the width as an extra independent
input. The field estimate is valid under *every* assignment
of the width for which that monomial passes the indicated
comparison. None of the intermediate divisions is a test.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
variable {B D : Box} {L H : HitFloor}

def atWidth (D : Box) (q : ℕ × D.Y) (w : ℝ) := pair D (D.slice q) w

structure Plan (B : Box) (L : HitFloor) where
  D : Box
  H : HitFloor
  R : (external B L).Change (external D H)
  retain : ∀ z, width B (R.map z) = width D z
  fixed : ∀ᶠ p in D.slices ×ˢ 𝓝 0, (R.map (atWidth D p.1 p.2)).1.1 = B.x (R.σ p.1.1)
  ordinary : Tendsto (fun p => (R.map (atWidth D p.1 p.2)).2) (D.slices ×ˢ 𝓝 0) (𝓝 B.b)

namespace Plan
variable (U : Plan B L)

abbrev value (q : ℕ × U.D.Y) (w : ℝ) := input B (U.R.map (atWidth U.D q w))
abbrev indices (q : ℕ × U.D.Y) (w : ℝ) := (U.R.σ q.1,(U.value q w).2)

theorem widths : U.H.r =ᶠ[atTop] L.r ∘ U.R.σ := by
  filter_upwards [U.R.hit] with i hi
  exact (U.retain _).symm.trans (congrArg (width B) hi)

variable {ι : Type} {l : Filter ι} {q : ι → ℕ × U.D.Y} {w : ι → ℝ}

theorem toSlice (hq : Tendsto q l U.D.slices) (hw : Tendsto w l (𝓝 0)) :
    Tendsto (fun t => U.indices (q t) (w t)) l B.slices :=
  (U.R.inc.tendsto_atTop.comp (tendsto_fst.comp hq)).prodMk (U.ordinary.comp (hq.prodMk hw))

theorem onSlice (hq : Tendsto q l U.D.slices) (hw : Tendsto w l (𝓝 0)) :
    (fun t => U.value (q t) (w t)) =ᶠ[l] fun t => B.slice (U.indices (q t) (w t)) :=
  ((hq.prodMk hw).eventually U.fixed).mono fun _ h => Prod.ext h rfl

theorem approach (hq : Tendsto q l U.D.slices) (hw : Tendsto w l (𝓝 0)) :
    Tendsto (fun t => U.value (q t) (w t)) l B.ranges :=
  ((B.slice_limit _).comp (U.toSlice hq hw)).congr' (U.onSlice hq hw).symm

def same (B : Box) (L : HitFloor) : Plan B L :=
  ⟨B,L,Change.same _,fun _ => rfl,Eventually.of_forall fun _ => rfl,by
    change Tendsto (fun p : (ℕ × B.Y) × ℝ => p.1.2) _ _
    exact tendsto_snd.comp tendsto_fst⟩

def extend (R : B.Change D) (T : Plan D (L.pull R.inc.tendsto_atTop)) : Plan B L where
  D := T.D
  H := T.H
  R := (carry R L).compose T.R
  retain := T.retain
  fixed := by
    filter_upwards [(T.toSlice tendsto_fst tendsto_snd).eventually R.fixed,
      T.onSlice tendsto_fst tendsto_snd] with p he hs
    exact (congrArg (Prod.fst ∘ R.map) hs).trans he
  ordinary := (R.ordinary.comp (T.toSlice tendsto_fst tendsto_snd)).congr'
    ((T.onSlice tendsto_fst tendsto_snd).symm.mono fun _ he => congrArg (Prod.snd ∘ R.map) he)

end Plan

def Terminal (D : Box) (t : D.Scalar) : Prop :=
  t = 0 ∨ ∃ (B : Chart) (a : Flags.Exponent B.n) (π : D.X × D.Y →L[ℝ] B.box.X × B.box.Y),
    t = B.W.monomial a ∘ π ∧ ∀ i, π (D.atHit i) = B.box.atHit i

structure Pending (B : Box) (F : B.Scalar) (L : HitFloor) (k : ℕ) extends Plan B L where
  test : D.Scalar
  terminal : Terminal D test
  power : ℕ
  negligible : H.Negligible (test ∘ D.atHit)
  estimate : ∀ {ι : Type} {l : Filter ι} (q : ι → ℕ × D.Y) (w : Floor l), Tendsto q l D.slices →
    Tendsto (fun i => test (D.slice (q i)) / w.r i ^ power) l (𝓝 0) →
    Tendsto (fun i => F (toPlan.value (q i) (w.r i)) / w.r i ^ k) l (𝓝 0)

end Hilbert16.Reexpansion.External

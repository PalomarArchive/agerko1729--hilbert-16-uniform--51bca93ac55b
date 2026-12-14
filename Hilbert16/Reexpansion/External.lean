module

public import Hilbert16.Elimination.Skeleton
public import Hilbert16.Reexpansion.Stages

@[expose] public section

/-!
# A numerical floor as an independent input (§8.77)

This chart is for the real reference maps. Its extra free
coordinate is the positive width itself. It is not divided
out when a map acts only on the old coordinates.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion
open Elimination Box

abbrev external (B : Box) (L : HitFloor) : Box where
  X := B.X × ℝ
  Y := B.Y
  free := B.free ×ˢ 𝓝 0
  x := fun i => (B.x i,L.r i)
  y := B.y
  b := B.b
  hx := B.hx.prodMk L.zero
  hy := B.hy

namespace External
variable (B : Box)

def input (z : (B.X × ℝ) × B.Y) := (z.1.1,z.2)
def width (z : (B.X × ℝ) × B.Y) := z.1.2
def pair (z : B.X × B.Y) (r : ℝ) := ((z.1,r),z.2)

@[simp] theorem first (z) (r) : input B (pair B z r) = z := rfl
@[simp] theorem second (z) (r) : width B (pair B z r) = r := rfl
@[simp] theorem both (z) : pair B (input B z) (width B z) = z := rfl

theorem input_cont : Continuous (input B) := (continuous_fst.comp continuous_fst).prodMk continuous_snd

variable {B} {D E : Box} {F : B.Scalar} {L : HitFloor}

theorem large (R : (external B L).Change D) :
    Tendsto (input B ∘ R.map ∘ D.slice) D.slices B.ranges :=
  ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd).comp R.large

theorem size (R : (external B L).Change D) :
    ∀ᶠ t in D.slices, width B (R.map (D.slice t)) = L.r (R.σ t.1) :=
  R.fixed.mono fun _ h => congrArg Prod.snd h

def carry (R : B.Change D) (L : HitFloor) :
    (external B L).Change (external D (L.pull R.inc.tendsto_atTop)) where
  σ := R.σ
  inc := R.inc
  dim := R.dim
  map := fun z => pair B (R.map (input D z)) (width D z)
  hit := R.hit.mono fun i hi => congrArg (fun z => pair B z (L.r (R.σ i))) hi
  cont := by
    filter_upwards [R.cont] with i hi
    have h₁ : ContinuousAt (R.map ∘ input D) (pair D (D.atHit i) (L.r (R.σ i))) :=
      hi.comp (f := input D) (x := pair D (D.atHit i) (L.r (R.σ i))) (input_cont D).continuousAt
    exact (h₁.fst.prodMk (continuousAt_fst.snd)).prodMk h₁.snd
  unique := by
    filter_upwards [R.unique] with i hi
    let p := pair D (D.atHit i) (L.r (R.σ i))
    filter_upwards [((input_cont D).tendsto p).eventually hi] with z hz he
    have hu := hz (congrArg (input B) he)
    have hw : width D z = width D p := congrArg (width B) he
    exact (both D z).symm.trans (congrArg₂ (pair D) hu hw)
  fixed := R.fixed.mono fun _ hi => Prod.ext hi rfl
  ordinary := R.ordinary

/-- A tolerance on a whole slice of independent ordinary
inputs. The change still hits exactly and is locally unique. -/
def Fitted (R : (external B L).Change D) (F : B.Scalar) (k : ℕ) : Prop :=
  Tendsto (fun t => F (input B (R.map (D.slice t))) / L.r (R.σ t.1)^k) D.slices (𝓝 0)

def Squeeze (B : Box) (F : B.Scalar) (L : HitFloor) : Prop :=
  ∀ k, ∃ (D : Box) (R : (external B L).Change D), Fitted R F k

theorem Squeeze.carry (R : B.Change D) (h : Squeeze D (F ∘ R.map) (L.pull R.inc.tendsto_atTop)) :
    Squeeze B F L := by
  intro k
  obtain ⟨E,T,he⟩ := h k
  exact ⟨E,(External.carry R L).compose T,he⟩

theorem Squeeze.factor {G M : B.Scalar} {c : ℝ} (h : Squeeze B G L)
    (he : ∀ᶠ t in B.slices, F (B.slice t) = M (B.slice t) * G (B.slice t))
    (hm : Tendsto (M ∘ B.slice) B.slices (𝓝 c)) : Squeeze B F L := by
  intro k
  obtain ⟨D,T,ht⟩ := h k
  refine ⟨D,T,?_⟩
  have hd := (hm.comp T.approach).mul ht
  rw [mul_zero] at hd
  refine hd.congr' ?_
  filter_upwards [T.approach.eventually he,T.onSlice] with t he hq
  have hv : input B (T.map (D.slice t)) = B.slice (T.inputs t) := congrArg (input B) hq
  dsimp only [comp_apply]
  rw [hv,he,mul_div_assoc]

end External
end Hilbert16.Reexpansion

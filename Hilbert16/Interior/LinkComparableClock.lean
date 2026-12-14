module

public import Hilbert16.Interior.LinkUniformComparable
public import Hilbert16.Interior.LinkDecode

@[expose] public section

/-! # The slope and released mismatch between two comparable clocks -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Interior.Links
open Flags Flags.Layout Elimination Transfer.Cluster
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {f g : C.box.Scalar} (H : Bridge.Clock C f) (K : Bridge.Clock C g)
  (v w : X →L[ℝ] ℝ) (I : Set (Ordinary C X))

def slope := K.a K.r / H.a H.r

theorem slope_pos : 0 < slope H K := div_pos K.pos H.pos

theorem view : C.layout.View (tags C X) I H.r := ⟨H.support _ H.pos.ne',fun i x _ => analytic_tags i x⟩

def principal : (view H I).Clock :=
  ⟨H.a,extra H v,fun x _ => analytic_extra H v x,fun j _ => H.support j⟩

def secondary : (view H I).Clock where
  c j := K.a j - slope H K * H.a j
  a y := extra K w y - slope H K * extra H v y
  analytic y _ := (analytic_extra K w y).sub (analyticAt_const.mul (analytic_extra H v y))
  dep j _ h := by
    by_cases hk : K.a j = 0
    · exact H.support j (fun he => h (by simp [hk,he]))
    exact K.support j hk

theorem secondary_eq (he : K.r = H.r) (x : FramePoint C X) :
    (secondary H K v w I).low H.r x = action K w x - slope H K * action H v x := by
  have ha : (slope H K:ℂ)*(H.a H.r:ℂ) = (K.a H.r:ℂ) := by
    rw [← Complex.ofReal_mul,slope,div_mul_cancel₀ _ H.pos.ne',he]
  simp only [View.Clock.low,secondary,action,he,Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,
    Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  linear_combination (x.1 H.r)*ha

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {ι : Type} {M : Letters ι} {J : Set Y} (F : Transfer.Cluster.Family M J)
  {R : Rates F.A} {k : Ordinary C X → Y}

theorem paired_clock (he : K.r = H.r) (hR : F.Admits R)
    (hk : AnalyticAt ℂ k (center C X)) (hj : k (center C X) ∈ J) :
    ∃ a, C.layout.UniformAction (center C X)
      (fun x => F.endpt (((action K w x - slope H K * action H v x)/action H v x,
         action H v x),k x.2)) a := by
  let I := interior {y | AnalyticAt ℂ k y ∧ k y ∈ J}
  have hm : I ∈ 𝓝 (center C X) := interior_mem_nhds.mpr
    (hk.eventually_analyticAt.and (hk.continuousAt.eventually (F.openJ.mem_nhds hj)))
  let D := F.reindex (V := I) isOpen_interior (fun _ h => (interior_subset h).1) (fun _ h => (interior_subset h).2)
  let P : Layout.Comparable (view H I) D :=
    ⟨principal H v I,secondary H K v w I,H.a H.r,H.pos,R,hR.letters,hR.positive⟩
  have hu : P.value = fun x => F.endpt (((action K w x - slope H K * action H v x)/action H v x,
         action H v x),k x.2) := by
    funext x
    change F.endpt (((secondary H K v w I).low H.r x / action H v x,action H v x),k x.2) = _
    exact congrArg (fun a => F.endpt ((a / action H v x,action H v x),k x.2)) (secondary_eq H K v w I he x)
  exact ⟨_,hu ▸ P.uniform hm⟩

end Hilbert16.Interior.Links

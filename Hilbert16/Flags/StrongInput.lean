module

public import Hilbert16.Flags.StrongModel

@[expose] public section

/-! Shift the inputs of an equation while keeping the dependent variable fixed. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] {b : E} {bg : Fin (n+1) → Y → ℂ} {y : Y}

def inputPoint (x : Point n ((Y × Point n Y) × E)) := append (shiftPoint (below x),x.2.2)
def inputOrd (t : (Y × Point n Y) × E) := (shiftOrd t.1,t.2)

omit [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] in
@[simp] lemma inputOrd_at (y : Y) (t : E) : inputOrd (n := n) ((y,0),t) = (y,t) := by
  simp [inputOrd,shiftOrd]

def fillInput (t : (Y × Point n Y) × E) : (Y × E) × Point n (Y × E) :=
  ((t.1.1,t.2),t.1.2.1,t.1.2.2,0)

lemma StrongValue.input {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ}
    (h : L.StrongValue (liftBG bg E) (y,b) F g) :
    L.GermValue (liftBG (liftBG bg (Point n Y)) E) ((y,0),b) (F ∘ inputPoint) (g ∘ inputOrd) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have ha : AnalyticAt ℂ (fillInput (n := n)) ((y,0),b) :=
    ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
      ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).prod
        ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_const))
  have he : fillInput (n := n) ((y,0),b) = ((y,b),0) := rfl
  unfold StrongValue at h
  rw [← he] at h
  refine (h.pull ha).congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro x
    change F (_,_,x.2.2 + 0) = F (_,_,x.2.2)
    rw [add_zero]; rfl
  intro t
  change g (_,t.2 + 0) = g (_,t.2)
  rw [add_zero]; rfl

lemma StrongMap.input [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {F : Point n (Y × E) → Z} {g : Y × E → Z}
    (h : L.StrongMap (liftBG bg E) (y,b) F g) :
    L.GermMap (liftBG (liftBG bg (Point n Y)) E) ((y,0),b) (F ∘ inputPoint) (g ∘ inputOrd) :=
  fun p => StrongValue.input (F := p ∘ F) (g := p ∘ g) (h p)

end Hilbert16.Flags.Layout



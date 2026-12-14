module

public import Hilbert16.Interior.LinkClock
public import Hilbert16.Flags.DisplacedAssign
public import Hilbert16.Interior.LinkUniformAction
public import Hilbert16.Interior.LinkUniformPower
public import Hilbert16.Flags.StationaryRules

@[expose] public section

/-!
# Transfer germs with independent argument displacements

Including the displacement among the ordinary variables allows
arbitrary jet directions even if the linear argument map has
deficient rank.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

abbrev graph := StateGraph.initial (System.start C) (System.total_start C)
abbrev bg := (System.start C).complexBG
abbrev fieldRing := Bridge.universalRing C
abbrev place := (graph C).pointAt (incline C.box.Y) Prod.snd
abbrev Ordinary (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :=
  ComplexSpace C.box.Y × ComplexSpace X
abbrev center (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] : Ordinary C X :=
  (incline C.box.Y C.box.b,0)
abbrev tags (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] := liftBG (bg C) (ComplexSpace X)
abbrev FramePoint (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :=
  Transfer.Point C.n (Ordinary C X)

def eval (w : C.box.X × C.box.Y) (v : X) : FramePoint C X := append (place C w,incline X v)

theorem point (w : C.box.X × C.box.Y) (v : X) :
    eval C w v = (fun i => (C.scales i w:ℂ),incline C.box.Y w.2,incline X v) := by
  refine Prod.ext (funext fun i => ?_) rfl
  change (↑((System.start C).node i.rev.rev w):ℂ) = _
  rw [Fin.rev_rev]
  exact congrArg Complex.ofReal (congrFun (System.start_node C i) w)

theorem environment :
    Tendsto (fun u : (C.box.X × C.box.Y) × X => eval C u.1 u.2)
      (C.box.nearby ×ˢ 𝓝 (0:X)) (C.layout.interiorFilter (tags C X) (center C X)) := by
  have hi := (incline X).continuous.tendsto 0
  rw [map_zero] at hi
  exact (C.layout.interiorFilter_append (bg C) _ (0:ComplexSpace X)).comp
    ((System.physical_initial _ (System.total_start C)).probe.interior.prodMap hi)

def Displaced (q : (Fin n → ℝ) →L[ℝ] X) (f : X → ℝ) :=
  ∃ F : FramePoint C X → ℂ, ∃ g : Ordinary C X → ℂ,
    C.layout.UniformAction (center C X) F g ∧
    ∀ᶠ w in C.box.nearby, ∀ᶠ v in 𝓝 (0:X),
      AnalyticAt ℝ f (q (C.back w)+v) ∧ F (eval C w v) = f (q (C.back w)+v)

variable {C} {q : (Fin n → ℝ) →L[ℝ] X} {f : X → ℝ}

theorem freeze_value {α : Type} {Y E : Type} {l : Filter α} {f : Flags.Frame α} {m : ℕ}
  {L : Layout f l m} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] {b : E} {bg : Fin (m+1) → Y → ℂ} {y : Y}
  {F : Transfer.Point m (Y × E) → ℂ} {g : Y × E → ℂ}
  (h : L.Displaced (liftBG bg E) (y,b) F g) :
  L.Displaced bg y (fun x => F (append (x,b))) (fun y => g (y,b)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  let r := fun t : Y × Transfer.Point m Y => (t,b)
  have ha : AnalyticAt ℂ r (y,0) := analyticAt_id.prod analyticAt_const
  exact h.input.pull (r := r) ha

theorem tag_hol (i) (_hi : C.layout.dep i) : AnalyticAt ℂ (tags C X i) (center C X) :=
  ((System.start C).analytic_complexBG i _).comp analyticAt_fst

theorem Displaced.mem (h : Displaced C q f) : f ∘ q ∘ C.back ∈ fieldRing C := by
  obtain ⟨F,g,h,he⟩ := h
  have hk : C.layout.UniformAction (incline C.box.Y C.box.b)
      (fun x => F (append (x,0))) (fun y => g (y,0)) := h.freeze
  apply (StateGraph.linked_initial (System.total_start C)).extensible_full
  refine (StateGraph.Extensible.input (G := graph C) hk).congr (he.mono fun w hw => ?_)
  change F (append (place C w,0)) = (f (q (C.back w)):ℂ)
  simpa [eval] using hw.self_of_nhds.2

end Hilbert16.Interior.Links

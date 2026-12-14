module

public import Hilbert16.Flags.TraceMotion
public import Hilbert16.Flags.RecordedWidth

@[expose] public section

/-! A scale embedding with moving ordinary arguments and
bounded, represented displacements in the scale inputs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Chart
open Flags Complexify Insertion Box.GermRing
variable {α : Type} {D : System α} {B : Box}
  (C : Chart) (G : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)

structure Slide (g : B.X × B.Y → C.box.X × C.box.Y) where
  ambient : Tendsto g B.nearby C.box.nearby
  goes : Tendsto g B.ranges C.box.ranges
  index : Fin C.n → Fin (D.n+1)
  inc : StrictMono index
  dep : ∀ i, C.positive i → G.chart.positive (index i)
  offset : ∀ i, C.W.Z i.rev ∘ g - G.W.Z (index i).rev ∈ (G.presented bg).ring
  small : ∀ i, Tendsto (C.W.Z i.rev ∘ g - G.W.Z (index i).rev) B.nearby (𝓝 0)
  ordinary : ∀ p : C.box.Y →L[ℝ] ℝ, (p ∘ Prod.snd) ∘ g ∈ (G.presented bg).ring

variable {C G bg} {g : B.X × B.Y → C.box.X × C.box.Y} (P : C.Slide G bg g) (h : G.Linked bg)

include P in
lemma Slide.ord_limit : Tendsto (Prod.snd ∘ g) B.nearby (𝓝 C.box.b) :=
  (Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)).comp P.ambient

include P h in
lemma Slide.apply {s : C.box.Y → ℝ} (hs : AnalyticAt ℝ s C.box.b) :
    (s ∘ Prod.snd) ∘ g ∈ (G.presented bg).ring :=
  Operates.apply h.probe.operates P.ordinary P.ord_limit hs

variable {E : Chart} {r : C.box.X × C.box.Y → E.box.X × E.box.Y}

def Cover.slide (Q : C.Cover G.chart g) : C.Slide G bg g where
  ambient := Q.ambient
  goes := Q.goes
  index := Q.index
  inc := Q.inc
  dep := Q.dep
  offset i := (G.presented bg).germ (G.presented bg).ring.zero_mem ((Q.scale i).mono fun _ h => (sub_eq_zero.mpr h).symm)
  small i := tendsto_const_nhds.congr' ((Q.scale i).mono fun _ h => (sub_eq_zero.mpr h).symm)
  ordinary p := by
    let L := project C.box.Y Complex.reCLM
    have ht := (p.analyticAt _).comp ((L.analyticAt _).comp
      ((Q.analytic.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _)))
    refine (G.presented bg).germ (mem (h.probe.presented_ordinary ht)) ?_
    exact Q.real.mono fun _ he => congrArg p ((congrArg L he).trans (project_re _ _))

def Slide.comp (Q : E.Cover C r) : E.Slide G bg (r ∘ g) where
  ambient := Q.ambient.comp P.ambient
  goes := Q.goes.comp P.goes
  index := P.index ∘ Q.index
  inc := P.inc.comp Q.inc
  dep i hi := P.dep _ (Q.dep _ hi)
  offset i := (G.presented bg).germ (P.offset _) (((Q.scale i).symm.comp_tendsto P.ambient).sub .rfl)
  small i := (P.small _).congr' (((Q.scale i).symm.comp_tendsto P.ambient).sub .rfl)
  ordinary p := by
    let L := project E.box.Y Complex.reCLM
    have ht := (p.analyticAt _).comp ((L.analyticAt _).comp
      ((Q.analytic.restrictScalars (𝕜 := ℝ)).comp ((incline C.box.Y).analyticAt _)))
    refine (G.presented bg).germ (P.apply h ht) ?_
    exact (P.ambient.eventually Q.real).mono fun _ he => congrArg p ((congrArg L he).trans (project_re _ _))

end Hilbert16.Elimination.Chart

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β : Type} {B J : Box} {D : System α} {V : System β}
  {G : StateGraph D B} {H : StateGraph V J} {bh : Fin (V.n+1) → ComplexSpace J.Y → ℂ}
  {g : J.X × J.Y → B.X × B.Y} (P : G.chart.Slide H bh g)

def rateSlide : D.M.RateMap V.M :=
  ⟨P.index,P.inc,fun i h => (H.positive_iff _).mp (P.dep _ ((G.positive_iff i).mpr h))⟩

lemma faithful_slide : (rateSlide P).Faithful :=
  faithful_of_shift _ P.goes fun i => ⟨0,(P.small i).mono_left J.ranges_le_nearby⟩

end Hilbert16.Insertion.StateGraph



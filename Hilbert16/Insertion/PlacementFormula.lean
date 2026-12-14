module

public import Hilbert16.Insertion.PlaceTrials
public import Hilbert16.Insertion.ProgramSigned

@[expose] public section

/-! The actual projected field and all rebuilt equations on the active chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}

open Reexpansion
variable {C} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    (r : Trials v s t) {σ τ : ℕ → ℕ} (hσ : StrictMono σ) {N : HitFloor}

namespace Placement
variable {r hσ} {n k : ℕ} (P : Placement r hσ τ N n k)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters) (hb : Core X.box.ranges X.graph.state)
  (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ)) (hu : v.Widths)

abbrev map : P.top.points →L[ℝ] X.points := (C.upper v.W).original.comp P.read.toContinuousLinearMap
abbrev index := σ ∘ P.active.τ
theorem inc : StrictMono P.index := hσ.comp P.active.inc

def fields : P.top.fields :=
  insert (F ∘ P.map) (pulled {f | C.UpTerm (input_goes v) f} P.read)

theorem zero : ∀ᶠ i in atTop, r.value n (P.read (P.top.box.atHit i)) = 0 :=
  (P.active.inc.tendsto_atTop.eventually P.exact_zero).mono fun i h => (congrArg _ (P.active.hit i)).trans h

theorem monomial (e : Exponent (B.system.n+1)) :
    P.top.chart.W.monomial e = (B.system.W.monomial e ∘ (C.upper v.W).physical) ∘ P.read := by
  rw [P.active.G.mono,P.active.I.mono]
  exact funext fun z => congrArg _ (P.active.physical z).symm

include d w hb in
theorem computed (u : s.E →L[ℝ] ℝ) : (u ∘ r.value n) ∘ P.read ∈ P.fields :=
  .inr ⟨_,r.computed d w hb n u,rfl⟩

include d w hb hτ hv hu in
theorem program (J : HitFloor) (hj : (J.pull hσ.tendsto_atTop).Visible N.r) :
    Program K X J {F} P.top P.fields P.index P.map := by
  let U := insert F C.seeds
  have h : Program K X J U P.top (pulled ((C.upper v.W).inputs U) P.read) P.index P.map :=
    P.active.program J U (fun f hf => (P.widths hτ hv hu f hf).transfer hj)
  have h' : Program K X J {F} P.top _ P.index P.map := h.before (by
    rintro f (rfl|hf)
    · exact .input rfl
    exact C.seed_calc J _ hf)
  apply h'.after P.inc
  rintro _ (rfl | ⟨f,hf,rfl⟩)
  · exact .input ⟨_,.inl (.inl (.inl ⟨F,.inl rfl,rfl⟩)),rfl⟩
  have ht : Tendsto P.read P.top.box.ranges (C.raisedBox (input_goes v)).ranges := by
    rw [C.raised_ranges]; exact P.active.goes
  refine Unscaled.calculated (D := P.top.chart) hf P.read.toContinuousLinearMap P.read.surjective ht (C.inputs_core _ d w hb) ?_
  intro g hg
  refine .input ⟨g,?_,rfl⟩
  rcases hg with (((⟨f,hf,rfl⟩ | h) | h) | h)
  · exact .inl (.inl (.inl ⟨_,.inr hf,rfl⟩))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h

end Placement

end Hilbert16.Insertion.Vertex.Centre

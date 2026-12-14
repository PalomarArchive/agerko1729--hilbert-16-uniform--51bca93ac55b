module

public import Hilbert16.Flags.Intrinsic.AxisStart
public import Hilbert16.Flags.Intrinsic.FolioPull
public import Hilbert16.Flags.Intrinsic.RegisterRestriction

@[expose] public section

/-! Replay of a register presentation through one ordinary
restriction. It suffices to transport its tree at one late input
register to a register containing all subsequent output tests. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Complexify Elimination Transfer
variable {α ι κ : Type} [Fintype ι] [Fintype κ] {D : System α} {B C : Box}
  {G : StateGraph D B} {H : StateGraph D C} (P : H.Folio ι) (s : Filter (Point D.n (ι→ℂ)))
  (Q : G.Folio ι) (t : Filter (Point D.n (ι→ℂ))) (p : B.X × B.Y → C.X × C.Y)

def AxisPulls := ∀ f ∈ (P.axisRing s).ring,f ∘ p ∈ (Q.axisRing t).ring

def Transfers (P : H.Folio ι) (Q : G.Folio ι) :=
  ∀ O ∈ 𝓝 (incline C.Y C.b),∀ᶠ t in P.m,∃ A ∈ 𝓝 (incline B.Y B.b),∃ R : D.wide.Register Q.bg Q.y,
    (P.regs t).panel.Transports R.panel (P.ρ '' O) (Q.ρ '' A) (D.n+1) ∧
    ∀ᶠ v in Q.m,(Q.regs v).Refines R

variable {P Q p s t}

lemma axis_of_root (hp : Tendsto p B.nearby C.nearby) (he : Q.view =ᶠ[B.nearby] P.view ∘ p)
    (h : ∀ U : Tree D.n (ι→ℂ) (D.n+1),P.OnAxis s U → ∃ V : Tree D.n (ι→ℂ) (D.n+1),Q.OnAxis t V ∧ V.root = U.root) :
    P.AxisPulls s Q t p := by
  rintro _ ⟨U,hu,hr⟩
  obtain ⟨V,hV,hf⟩ := h U hu
  refine ⟨V,hV,?_⟩
  rw [hf]
  exact (he.fun_comp U.root).trans (hr.comp_tendsto hp)

theorem Transfers.axis (h : P.Transfers Q) [P.m.NeBot] (ht : t ≤ s)
    (hp : Tendsto p B.nearby C.nearby) (he : Q.view =ᶠ[B.nearby] P.view ∘ p) :
    P.AxisPulls s Q t p := by
  refine axis_of_root hp he fun U hU => ?_
  obtain ⟨O,ho,hu⟩ := hU.1.legal
  obtain ⟨a,hu,A,hA,R,hR,hf⟩ := ((hU.1.eventually hu).and (h O ho)).exists
  obtain ⟨V,hV,he,_⟩ := hR U hu
  have hv : Q.Fits V := ⟨⟨A,hA,hV.legal⟩,hf.mono fun _ h => h.checked hV.checked⟩
  exact ⟨V,⟨hv,by rw [he];exact hU.2.filter_mono ht⟩,he⟩

variable {T : Parameter} {E : StateGraph D (T.box B)} {R : E.Folio ι} {f : (T.box B).Scalar} {u : B.Scalar}

theorem AxisPulls.basics (h : R.AxisPulls s Q t (T.sectionAt u)) (ht : G.RealPivot T E f u) (hb : R.AxisBasics s) : Q.AxisBasics t := by
  refine ⟨fun {g} hg => ?_,fun a => (Q.axisRing t).germ (h _ (hb.power a)) (ht.powers a)⟩
  have hv : AnalyticAt ℝ (g ∘ Prod.fst) (B.b,T.c) := hg.comp_of_eq analyticAt_fst rfl
  exact h _ (hb.ordinary hv)

end Hilbert16.Insertion.StateGraph.Folio

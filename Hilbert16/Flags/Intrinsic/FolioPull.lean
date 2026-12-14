module

public import Hilbert16.Flags.Intrinsic.FolioStart
public import Hilbert16.Flags.Intrinsic.Complete

@[expose] public section

/-! Replay of a register presentation through one ordinary
restriction. It suffices to transport its tree at one late input
register to a register containing all subsequent output tests. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Complexify Elimination Transfer
variable {α ι κ : Type} [Fintype ι] [Fintype κ] {D : System α} {B C : Box}
  {G : StateGraph D B} {H : StateGraph D C} (P : H.Folio ι)
  (Q : G.Folio κ) (p : B.X × B.Y → C.X × C.Y)

def Pulls := ∀ f ∈ P.algebra.ring,f ∘ p ∈ Q.algebra.ring

def Transports (P : H.Folio ι) (Q : G.Folio ι) :=
  ∀ O ∈ 𝓝 (incline C.Y C.b),∀ᶠ t in P.m,∃ A ∈ 𝓝 (incline B.Y B.b),∃ R : D.wide.Register Q.bg Q.y,
    (P.regs t).panel.Transports R.panel (P.ρ '' O) (Q.ρ '' A) (D.n+1) ∧
    ∀ᶠ v in Q.m,(Q.regs v).Fewer R

variable {P Q p}

lemma pulls_of_root {Q : G.Folio ι} (hp : Tendsto p B.nearby C.nearby) (he : Q.view =ᶠ[B.nearby] P.view ∘ p)
    (h : ∀ U : Tree D.n (ι→ℂ) (D.n+1),P.Fits U → ∃ V : Tree D.n (ι→ℂ) (D.n+1),Q.Fits V ∧ V.root = U.root) :
    P.Pulls Q p := by
  rintro _ ⟨U,hu,hr⟩
  obtain ⟨V,hV,hf⟩ := h U hu
  refine ⟨V,hV,?_⟩
  rw [hf]
  exact (he.fun_comp U.root).trans (hr.comp_tendsto hp)

theorem Transports.pulls {Q : G.Folio ι} (h : P.Transports Q) [P.m.NeBot]
    (hp : Tendsto p B.nearby C.nearby) (he : Q.view =ᶠ[B.nearby] P.view ∘ p) :
    P.Pulls Q p := by
  refine pulls_of_root hp he fun U hU => ?_
  obtain ⟨O,ho,hu⟩ := hU.legal
  obtain ⟨t,hu,A,hA,R,hR,hf⟩ := ((hU.eventually hu).and (h O ho)).exists
  obtain ⟨V,hV,he,_⟩ := hR U hu
  exact ⟨V,⟨⟨A,hA,hV.legal⟩,hf.mono fun _ h => h.checked hV.checked⟩,he⟩

variable {T : Parameter} {E : StateGraph D (T.box B)} {R : E.Folio ι} {f : (T.box B).Scalar} {u : B.Scalar}

theorem Pulls.basics (h : R.Pulls Q (T.sectionAt u)) (ht : G.RealPivot T E f u) (hb : R.Basics) : Q.Basics := by
  refine ⟨fun {g} hg => ?_,fun a => Q.algebra.germ (h _ (hb.power a)) (ht.powers a)⟩
  have hv : AnalyticAt ℝ (g ∘ Prod.fst) (B.b,T.c) := hg.comp_of_eq analyticAt_fst rfl
  exact h _ (hb.ordinary hv)

end Hilbert16.Insertion.StateGraph.Folio

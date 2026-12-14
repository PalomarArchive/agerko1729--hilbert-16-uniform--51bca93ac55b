module

public import Hilbert16.Flags.Intrinsic.AxisRegistry

@[expose] public section

/-! A germ of the physical coordinate map determines the
ring of real readouts. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
    (P : G.Folio ι) (v : B.X × B.Y → Point D.n (ι→ℂ)) (s : Filter (Point D.n (ι→ℂ)))
    {q : ℕ} {U : Tree D.n (ι→ℂ) q}

def repoint : G.Folio ι := {P with view := v}

lemma repoint_self : P.repoint P.view = P := rfl

lemma repoint_fits : (P.repoint v).Fits U ↔ P.Fits U :=
  ⟨fun h => ⟨h.legal,h.checked⟩,fun h => ⟨h.legal,h.checked⟩⟩

lemma repoint_onAxis {V : Tree D.n (ι→ℂ) (D.n+1)} : (P.repoint v).OnAxis s V ↔ P.OnAxis s V :=
  and_congr (P.repoint_fits v) Iff.rfl

private lemma same_algebra (S T : B.GermRing) (h : S.ring=T.ring) : S=T := by
  cases S;cases T;cases h;rfl

variable {v} (he : P.view =ᶠ[B.nearby] v)
include he

theorem repoint_ring : (P.repoint v).axisRing s = P.axisRing s := by
  refine same_algebra _ _ (SetLike.ext fun f => ?_)
  constructor
  · rintro ⟨V,hV,h⟩
    exact ⟨V,(P.repoint_onAxis v s).mp hV,(he.fun_comp V.root).trans h⟩
  rintro ⟨V,hV,h⟩
  exact ⟨V,(P.repoint_onAxis v s).mpr hV,(he.symm.fun_comp V.root).trans h⟩

theorem repoint_tests (h : P.AxisTests s) : (P.repoint v).AxisTests s := by
  refine ⟨fun {U} {_} hu hr => h.real ((P.repoint_onAxis v s).mp hu) ((he.fun_comp U.root).trans hr),
    fun hu ho hc => h.controls ((P.repoint_onAxis v s).mp hu) ho hc⟩

end Hilbert16.Insertion.StateGraph.Folio

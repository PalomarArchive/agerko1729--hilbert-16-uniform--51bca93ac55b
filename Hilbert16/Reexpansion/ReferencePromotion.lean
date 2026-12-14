module

public import Hilbert16.Reexpansion.RawPromotion

@[expose] public section

/-! Real lift from the lower decision tree, before re-expanding its chart. -/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box Box.Axis

variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {P : Language} {L : HitFloor} {hw : L.Visible S.w}

theorem dominant_of_squeeze (h : Squeeze A.rest S.C.H (S.floor hw)) :
    ∃ D : Box, Nonempty (Dominant S.C (S.floor hw) D) := by
  obtain ⟨D,R,hR⟩ := h (2*m.factorial)
  obtain ⟨σ,ε,hs,hn,he⟩ := signed (S.w ∘ R.σ)
  exact ⟨D.sub σ hs,⟨R.compose (Change.subseq D σ hs),ε,hn,he,hR.sub σ hs⟩⟩

theorem dominant_of_skeleton (hs : SmallExit P) (h : P.Skeleton S.lower S.C.H (S.floor hw)) :
    ∃ D : Box, Nonempty (Dominant S.C (S.floor hw) D) :=
  dominant_of_squeeze (squeeze hs h (spreads (analytic_mass S.C)))

theorem dominant_of_slices (h : Tendsto (fun t => S.C.H (A.rest.slice t) / (S.floor hw).r t.1^(2*m.factorial))
    A.rest.slices (𝓝 0)) :
    ∃ D : Box, Nonempty (Dominant S.C (S.floor hw) D) := by
  let E := external A.rest (S.floor hw)
  have hr : Fitted (Change.same E) S.C.H (2*m.factorial) := h
  obtain ⟨σ,ε,hs,hn,he⟩ := signed S.w
  exact ⟨E.sub σ hs,⟨(Change.same E).compose (Change.subseq E σ hs),ε,hn,he,hr.sub σ hs⟩⟩

/-- This exact product construction works when the reference
map itself belongs to the required analytic language. -/
theorem Dominant.promote {D : Chart} (V : Dominant S.C (S.floor hw) D.box)
    (he : P.records.Valid B D V.range.change F) (hm : D.Monomial V.scale) :
    Nonempty (P.Promotion S) :=
  ⟨D,V.lift,V.range,he,hm,V.ε,V.nz,V.transverse,V.mass⟩

end Hilbert16.Reexpansion.External

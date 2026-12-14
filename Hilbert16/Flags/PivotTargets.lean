module

public import Hilbert16.Flags.ProfileSolve
public import Hilbert16.Flags.RealBackground

@[expose] public section

/-! Buffered complex selection for a real regular pivot
read on the linked chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar} {A : B.Axis} {u : A.rest.Scalar}
  (hs : D.M.TestTerm bg (incline B.Y B.b) F)
  (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) (hr : A.RootGraph f u)
include h hs he hr

theorem Linked.complex_pivot :
    ∃ c : ℝ,D.M.PivotProfile (realCoords B.Y B.b) bg (incline B.Y A.dir) F c := by
  obtain ⟨ht,c,hc,hu⟩ := h.pivot_limit hs he hr
  obtain ⟨g,hg,hv,hp⟩ := h.signed_jets hs.signed he (Box.bounded_of_limit hr.base)
  have : B.nearby.NeBot := (B.hits.mono_right B.ranges_le_nearby).neBot
  have : (D.M.interiorFilter bg (incline B.Y B.b)).NeBot := h.probe.interior.neBot
  exact ⟨c,⟨g,hg,tendsto_nhds_unique hv ht,hp⟩,hs.signed.analytic,Complex.ofReal_ne_zero.mpr hc,hu,inf_le_right,D.M.interiorFilter_snd _ _⟩

theorem Linked.solve_buffered {β : Type} {m : Filter β} {b C ε : ℝ} {d : ℕ}
    {Q : β → Gaussian.Request (Fin (Module.finrank ℝ B.Y)) (d+2)}
    {P : D.M.TargetFamily m b (Y := ComplexSpace B.Y)} (hd : 0 < d)
    (hp : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q (realCoords B.Y B.b) C m) (hε : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ D.M.targetCore (P.anchor x) (P.background x) b (Fin.last D.n) (1+ε))
    (hv : P.Vanishes Q (realCoords B.Y B.b) bg F (d+3)) :
    ∃ s,P.Solves (realCoords B.Y B.b) bg (incline B.Y A.dir) F s (d+3) := by
  obtain ⟨c,hc'⟩ := h.complex_pivot hs he hr
  exact TargetFamily.solve_buffered h.analytic h.symmetric hc' hd hp ht hε hc hv

end Hilbert16.Insertion.StateGraph




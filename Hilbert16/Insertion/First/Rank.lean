module

public import Hilbert16.Insertion.First.Cost

@[expose] public section

/-! The pivot and remaining inputs form a square coordinate
map with a power bound on its inverse at the selected points. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}

theorem AffineCore.slope (h : AffineCore l f) : BoundedSlope l f := by
  obtain ⟨L,u,hu,rfl⟩ := h
  exact ((BoundedSlope.linear L).pair hu.slope).map
    (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

theorem extends_floor (L : HitFloor) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    ∃ J : HitFloor, (J.pull hs.tendsto_atTop).Visible L.r := by
  classical
  let p := fun i => if i ∈ Set.range σ then invFun σ i else i
  have hi (i) : p (σ i) = i := by
    unfold p
    rw [ite_eq_left (mem_range_self _),leftInverse_invFun hs.injective]
  have ht : Tendsto p atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (σ b)] with i hb hh
    by_cases h : i ∈ Set.range σ
    · obtain ⟨j,rfl⟩ := h
      rw [hi]
      exact hs.le_iff_le.mp hh
    simpa only [p,ite_eq_right h] using hb
  let J := L.pull ht
  exact ⟨J,(J.pull hs.tendsto_atTop).visible_r.congr (Eventually.of_forall fun i => congrArg L.r (hi i))⟩

end Hilbert16.Insertion

namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)

namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)

theorem signed_of_widths (w : K.WidthRules) (a : K.Parameters) (J : HitFloor)
    (hv : ∀ u ∈ W.widths, J.Visible (u ∘ (C.upper W).physical ∘ x)) :
    P.field ∈ K.algebra P.top.chart := by
  obtain ⟨L,hL⟩ := extends_floor J hs
  exact P.signed w a L fun u hu => (hv u hu).transfer hL

namespace Return
variable {P} (S : P.Return)

theorem rank_eq : rank S.Y.box = Module.finrank ℝ (W.Inputs × ℝ) := by
  rw [S.dim,← rank_axis P.axis,← P.turn.toLinearEquiv.finrank_eq]
  simp only [rank,Module.finrank_prod,Module.finrank_self]

theorem dimension : S.Y.box.dim ≤ Module.finrank ℝ W.Ord + 1 := by
  have ht := S.free.toLinearMap.finrank_le_finrank_of_surjective S.onto
  have h := S.rank_eq
  simp only [rank,Workspace.Inputs,Module.finrank_prod,Module.finrank_self] at h
  change Module.finrank ℝ S.Y.box.Y ≤ Module.finrank ℝ (A.E × W.slots.V × W.P) + 1
  rw [Module.finrank_prod,Module.finrank_prod]
  omega

theorem regular (d : K.Differential) (w : K.WidthRules) :
    ∀ᶠ i in atTop, Bijective (fderiv ℝ S.input (S.Y.box.atHit i)) := by
  filter_upwards [(S.input_controls d w (S.floor.visible_r)).injective] with i hi
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank S.rank_eq
    (f := (fderiv ℝ S.input (S.Y.box.atHit i)).toLinearMap)).mp hi⟩
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre

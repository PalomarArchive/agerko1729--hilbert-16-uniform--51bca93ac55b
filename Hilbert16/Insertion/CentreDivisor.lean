module

public import Hilbert16.Insertion.ClearedRoot

@[expose] public section

/-! A denominator seen at the current scale stays visible upon
passing to the derivative centre when the height is of that scale. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {K : GraphRules} {D : Chart} {f : D.Scalar} {L : HitFloor}

theorem Divisor.represent (h : Divisor D L f) :
    ∃ (a : Exponent D.n) (c : ℝ), c ≠ 0 ∧ Tendsto (D.W.normalize a f) D.box.ranges (𝓝 c) ∧
      L.Visible (D.values (D.W.monomial a)) := by
  obtain ⟨a,c,hc,ht⟩ := h.joint
  refine ⟨a,c,hc,ht,?_⟩
  refine h.visible.factor (Floor.moderate_of_limit (ht.comp D.box.hits)) ?_
  exact Eventually.of_forall fun _ => (div_mul_cancel₀ _ (D.W.pos _ _).ne').symm

variable {α : Type} {M : System α} {B : Box} {G : StateGraph M B}
  {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m)
  (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) {N : ℝ}
  (hw : ∀ᶠ i in atTop, |A.w F m i| ≤ N * L.r i)
include hg hf hw

theorem centre_visible (a : Exponent (M.n+1)) (hv : L.Visible (G.chart.values (G.W.monomial a))) :
    L.Visible (baseWidth C G a ∘ A.rest.atHit) := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · have ht := ((G.W.large h _).comp (StateGraph.embed_goes C)).comp A.rest.hits
    exact ⟨0,1,one_pos,(ht.eventually_ge_atTop 1).mono fun _ h => by
      rw [pow_zero,mul_one,Real.norm_eq_abs]; exact h.trans (le_abs_self _)⟩
  · rw [baseWidth,G.W.one]
    exact Floor.visible_of_limit tendsto_const_nhds one_ne_zero
  have hh : L.Visible (fun i => movedWidth C G a (A.rest.atHit i,A.w F m i)) :=
    hv.congr ((realize_hit C).mono fun _ hz => congrArg (G.W.monomial a) hz.symm)
  have hr := divisor_ratio C hg hf h A.rest.hits (Axis.w_limit C) hw (Or.inr hh)
  exact hh.factor (Floor.moderate_of_limit hr)
    (Eventually.of_forall fun _ => (div_mul_cancel₀ _ (G.W.pos _ _).ne').symm)

theorem Divisor.centre {H : StateGraph M A.rest} {u : B.Scalar}
    (he : H.push =ᶠ[A.rest.nearby] G.push ∘ StateGraph.embed C)
    (h : Divisor G.chart L u) :
    Divisor H.chart L (u ∘ StateGraph.embed C) := by
  obtain ⟨a,c,hc,ht,hv⟩ := h.represent
  have hs := ht.comp (StateGraph.embed_goes C)
  have hb := centre_visible C hg hf hw a hv
  refine ⟨⟨a,c,hc,?_⟩,?_,(A.root_contact C).nearby.eventually h.nonzero⟩
  · refine hs.congr' ?_
    filter_upwards [StateGraph.aligned C he a] with z hz
    exact congrArg (u (StateGraph.embed C z) / ·) hz.symm
  exact ((Floor.visible_of_limit (hs.comp A.rest.hits) hc).mul hb).congr
    (Eventually.of_forall fun _ => div_mul_cancel₀ _ (G.W.pos _ _).ne')

end Hilbert16.Insertion

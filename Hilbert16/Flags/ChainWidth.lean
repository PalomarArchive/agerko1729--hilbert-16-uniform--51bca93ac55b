module

public import Hilbert16.Flags.ChainOffsets

@[expose] public section

/-! A power that exceeds each individual chain cost can absorb the offsets. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {c : Fin (D.n+1) → ℝ} {e : Exponent (D.n+1)}

lemma System.Subordinate.coversLoss (h : D.Subordinate e) : D.CoversLoss c e := by
  have hh (s : List (Fin (D.n+1))) (ht : ∀ j ∈ s,D.M.dep j) : D.Subordinate (e-D.cost s) := by
    induction s generalizing e with
    | nil => simpa [System.cost] using h
    | cons i s ih =>
      obtain ⟨hi,hs⟩ := List.forall_mem_cons.mp ht
      simpa only [System.cost,List.map_cons,List.sum_cons,sub_add_eq_sub_sub] using ih (h.subtract hi) hs
  exact fun s hs => sub_pos.mp (hh s (System.changes_dependent hs)).pos

namespace StateGraph
variable (H : StateGraph D B) {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

lemma power_cost (s : List (Fin (D.n+1))) (hs : ∀ j ∈ s,D.M.dep j) (he : D.cost s < e) :
    Tendsto (H.factors s * H.W.monomial e) B.nearby (𝓝 0) := by
  induction s generalizing e with
  | nil =>
    rw [show H.factors [] = 1 from rfl,one_mul]
    exact Box.tendsto_nearby (H.W.small he _) ((((H.W.regular_monomial e).analytic H.scales_analytic).filter_mono
      B.ranges_le_nearby).mono fun _ hw => hw.continuousAt)
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.forall_mem_cons.mp hs
    have he : D.cost s < e-D.logWeight i := lt_sub_iff_add_lt'.mpr he
    have ht := (D.bg_analytic i _).rexp.continuousAt.tendsto.comp
      (Box.tendsto_nearby H.target (H.analytic.mono fun _ h => h.continuousAt))
    have hv := (ih hs he).mul ht
    rw [zero_mul] at hv
    refine hv.congr' (.of_forall fun w => ?_)
    simp only [comp_apply,factors,List.map_cons,List.prod_cons,Pi.mul_apply,mul_assoc,← H.scale_power hi]
    ring

structure WeightedWidth (H : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)
    (c : Fin (D.n+1) → ℝ) (r : B.Scalar) : Prop where
  small : H.Weighted bg (D.changes c) r
  inverse : r⁻¹ ∈ (H.presented bg).ring
  nonzero : ∀ᶠ w in B.nearby, r w ≠ 0

theorem weighted_width (h : D.CoversLoss c e) : H.WeightedWidth bg c (H.W.monomial e) := by
  refine ⟨⟨H.presented_monomial _ _ _ e,fun s hs => H.power_cost s (System.changes_dependent hs) (h _ hs)⟩,
    ?_,.of_forall fun w => (H.W.pos _ _).ne'⟩
  refine (H.presented bg).germ (H.presented_monomial _ _ _ (-e)) (.of_forall fun w => ?_)
  simp only [Pi.inv_apply,Scales.monomial,Scales.charge_neg,Pi.neg_apply,neg_neg,Real.exp_neg,inv_inv]

end StateGraph

lemma Parameter.weighted (P : Parameter) {G : StateGraph D B} {bg q} {f : B.Scalar}
    (h : G.Weighted bg q f) : (P.graph G).Weighted (P.background G bg) q (f ∘ P.old B) := by
  refine ⟨P.presented (G := G) (bg := bg) h.mem,fun s hs => ?_⟩
  have he : (P.graph G).factors s = G.factors s ∘ P.old B := by
    funext w
    unfold StateGraph.factors
    simp only [comp_apply]
    have hu : (fun i : Fin (D.n+1) => (P.graph G).W.Z i.rev w) = (fun i => G.W.Z i.rev (P.old B w)) := rfl
    rw [hu]
  rw [he]
  exact (h.decay s hs).comp (P.cover G).ambient

end Hilbert16.Insertion

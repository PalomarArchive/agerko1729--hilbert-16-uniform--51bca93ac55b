module

public import Hilbert16.Flags.LinkedCenter

@[expose] public section

/-! A positive power ahead of every logarithmic child is
smaller than every finite product of inverse dependent scales. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {B : Box} (D : System α)

namespace System

def logWeight (i : Fin (D.n+1)) : Exponent (D.n+1) := toLex (fun j => D.M.coeff i j.rev)

def Subordinate (a : Exponent (D.n+1)) := ∃ j, 0 < ofLex a j ∧ (∀ k < j,ofLex a k = 0) ∧
  ∀ i,D.M.dep i → D.M.child i < j.rev

variable {D} {a : Exponent (D.n+1)}

lemma Subordinate.pos (h : D.Subordinate a) : 0 < a := by
  obtain ⟨j,hj,hk,_⟩ := h
  exact ⟨j,fun k h => (hk k h).symm,hj⟩

lemma Subordinate.subtract (h : D.Subordinate a) {i} (hi : D.M.dep i) : D.Subordinate (a-D.logWeight i) := by
  obtain ⟨j,hj,hk,he⟩ := h
  have hu (k : Fin (D.n+1)) (h : k ≤ j) : ofLex (a - D.logWeight i) k = ofLex a k := by
    change ofLex a k - D.M.coeff i k.rev = _
    have hv : D.M.coeff i k.rev = 0 := by
      by_contra hn
      exact (not_lt_of_ge (D.M.coeff_le_child hn)) ((he _ hi).trans_le (Fin.rev_le_rev.mpr h))
    rw [hv,sub_zero]
  exact ⟨j,by rwa [hu j le_rfl],fun k h => (hu k h.le).trans (hk _ h),he⟩

lemma subordinate_fastest (h : 0 < ofLex a 0) : D.Subordinate a :=
  ⟨0,h,fun _ hk => (not_lt_of_ge (Fin.zero_le _) hk).elim,
    fun i hi => (D.M.child_lt hi).trans_le (by simpa only [Fin.rev_zero] using Fin.le_last i)⟩

end System

namespace StateGraph
variable {D} (G : StateGraph D B) {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
  {a : Exponent (D.n+1)}

lemma scale_power {i} (hi : D.M.dep i) (a : Exponent (D.n+1)) (w) :
    G.W.Z i.rev w * G.W.monomial a w = G.W.monomial (a - D.logWeight i) w * Real.exp (D.bg i (G.state w)) := by
  have he : G.W.charge (D.logWeight i) w = ∑ j,D.M.coeff i j * G.W.Z j.rev w := by
    simp only [Scales.charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (∑ j : Fin (D.n+1), D.M.coeff i j.rev * G.W.Z j w) = _
    simpa using (Equiv.sum_comp Fin.revPerm (fun j : Fin (D.n+1) => D.M.coeff i j * G.W.Z j.rev w))
  have hp : 0 < G.W.Z i.rev w := by
    simp only [W,System.W,comp_apply,Fin.rev_rev,D.dependent hi,Real.exp_pos]
  rw [← Real.exp_log hp,G.dependent_log hi,← he]
  simp only [Scales.monomial,sub_eq_add_neg,Scales.charge_add,Scales.charge_neg,Pi.add_apply,Pi.neg_apply,
    ← Real.exp_add]
  congr 1
  ring

theorem offset_power (h : D.Subordinate a) : G.Offset (G.W.monomial a) := by
  intro s
  induction s generalizing a with
  | nil =>
    simp only [List.map_nil,List.prod_nil,one_mul]
    exact Box.tendsto_nearby (G.W.small h.pos _) ((((G.W.regular_monomial a).analytic G.scales_analytic).filter_mono
      B.ranges_le_nearby).mono fun _ hw => hw.continuousAt)
  | cons i s ih =>
    have ht := (D.bg_analytic i.1 _).rexp.continuousAt.tendsto.comp
      (Box.tendsto_nearby G.target (G.analytic.mono fun _ h => h.continuousAt))
    have hv := (ih (h.subtract i.2)).mul ht
    rw [zero_mul] at hv
    refine hv.congr' (.of_forall fun w => ?_)
    simp only [comp_apply,List.map_cons,List.prod_cons,dependentLevels,mul_assoc,← G.scale_power i.2]
    ring

theorem width_power (h : D.Subordinate a) : G.WidthAt bg (G.W.monomial a) := by
  refine ⟨⟨G.presented_monomial _ _ _ a,G.offset_power h⟩,?_,.of_forall fun w => (G.W.pos _ _).ne'⟩
  refine (G.presented bg).germ (G.presented_monomial _ _ _ (-a)) (.of_forall fun w => ?_)
  simp only [Pi.inv_apply,Scales.monomial,Scales.charge_neg,Pi.neg_apply,neg_neg,Real.exp_neg,inv_inv]

end StateGraph
end Hilbert16.Insertion



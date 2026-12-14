module

public import Hilbert16.Elimination.Site
public import Hilbert16.Elimination.RegularField

@[expose] public section

/-! Centre conclusions which do not require changing the lower variables. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Site
open Flags Box
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)

def Direct : Prop := A.rest.Identical S.C.H ∨ ∃ (a : Exponent S.n) (c : ℝ), 0 < a ∧
  Tendsto (S.W.normalize a S.C.H) A.rest.ranges (𝓝 c) ∧
    Tendsto (fun i => S.W.monomial a (A.rest.atHit i) / S.w i^(2*m.factorial)) atTop (𝓝 0)

theorem direct_of_small (T : S.W.First S.C.H) {L : HitFloor} (hw : L.Visible S.w)
    (h : L.Negligible (S.lower.values (S.W.monomial T.order))) : S.Direct := by
  have ha : 0 < T.order := by
    rcases lt_trichotomy T.order 0 with ha|he|ha
    · have ht := (S.W.large ha _).comp A.rest.hits
      exact (not_tendsto_nhds_of_tendsto_atTop ht 0 h.zero).elim
    · have ht : Tendsto (S.lower.values (S.W.monomial T.order)) atTop (𝓝 1) := by
        rw [he,S.W.one]; exact tendsto_const_nhds
      exact (one_ne_zero (tendsto_nhds_unique ht h.zero)).elim
    exact ha
  exact Or.inr ⟨_,_,ha,T.limit.self_of_nhds,(h.div (hw.pow _)).zero⟩

theorem direct_of_unit (T : S.W.First S.C.H) (hc : T.coeff A.rest.b ≠ 0)
    (h : Tendsto (fun i => S.mass i / S.w i^(2*m.factorial)) atTop (𝓝 0)) : S.Direct := by
  have ht : Tendsto (fun i => S.mass i / S.W.monomial T.order (A.rest.atHit i)) atTop (𝓝 (T.coeff A.rest.b)) :=
    T.limit.self_of_nhds.comp A.rest.hits
  have hg : Tendsto (S.W.monomial T.order ∘ A.rest.atHit) atTop (𝓝 0) := by
    have hh := (S.C.mass_limit.comp A.rest.hits).div ht hc
    rw [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [ht.eventually_ne hc] with i hi
    have hn : S.mass i ≠ 0 := fun h => hi (by rw [h,zero_div])
    exact div_div_cancel₀ hn
  have ha : 0 < T.order := by
    rcases lt_trichotomy T.order 0 with ha|he|ha
    · exact (not_tendsto_nhds_of_tendsto_atTop ((S.W.large ha _).comp A.rest.hits) 0 hg).elim
    · rw [he,S.W.one] at hg
      exact (one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) hg)).elim
    exact ha
  refine Or.inr ⟨_,_,ha,T.limit.self_of_nhds,?_⟩
  have hh := h.div ht hc
  rw [zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually_ne hc] with i hi
  have hn : S.mass i ≠ 0 := fun h => hi (by rw [h,zero_div])
  change S.mass i / _ / (S.mass i / _) = _
  rw [div_right_comm,div_div_cancel₀ hn]

end Hilbert16.Elimination.Site

module

public import Hilbert16.Insertion.First.CostPlan
public import Hilbert16.Insertion.AdjustedCoefficients

@[expose] public section

/-! The two full returns use finite Taylor depth even
when the centres have arbitrarily small monomial width. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
include d w a

set_option maxHeartbeats 900000 in
theorem replays : Replays K := by
  intro X F A m C B T L v s t r σ τ hσ N e M hb hτ he hf ord _ hW hv hμ hi hm
  have ht := hτ.tendsto_atTop
  obtain ⟨q,b,c,hq,hb',hc,hE⟩ := Placement.costs d w a ht hv ord he.le hμ
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt c
  filter_upwards [eventually_ge_atTop k₀] with k hk
  filter_upwards [eventually_ge_atTop k] with n hn
  intro P S ha
  have hj := P.adjusted S ht hi hm ha
  have hck : c ≤ (k:ℝ) := hk₀.le.trans (Nat.cast_le.mpr hk)
  have hbk := hc.trans hck
  have hpos := (Nat.cast_nonneg _).trans_lt hb'
  obtain ⟨ξ,hξ,_,⟨R⟩⟩ := P.execute S d w a hb ht hv hW ha hj (hpos.trans_le hbk) hck hn hE
  have hξ' : S.setup.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ P.shadowHits S := by
    rw [hξ]; exact (P.places S ht).symm
  refine ⟨R.Q,ξ,hξ',R.path,R.zero s.dim,?_⟩
  have hp : IntervalPower (P.budget S) q (v.W.factor e ∘ P.locations S) :=
    S.index_inc.tendsto_atTop.eventually hq
  have hx := B.box.hits.comp (ht.comp S.index_inc.tendsto_atTop)
  intro l hl i
  exact hj.coefficients d w hb hξ R hx hξ' hbk (Nat.cast_le.mpr hn) he.le hp hb' l hl (hf l hl) i

end Hilbert16.Insertion.Vertex.Centre


module

public import Hilbert16.Insertion.ContactJets

@[expose] public section

/-! In the signed algebra, bounds for all ordinary jets on the
hit sequence force nonnegative leading order. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.GraphRules.Signed
open Elimination Box
variable {K : GraphRules} {D : Chart} {f : D.Scalar} (s : K.Signed D f)
include s

theorem order_of_jets (H : D.W.First f) (hb : D.box.JetBound f) : 0 ≤ H.order := by
  by_contra! hn
  let w := (D.W.monomial H.order)⁻¹
  have ht : D.box.Converges w (fun _ => 0) :=
    Eventually.of_forall fun y => tendsto_inv_atTop_zero.comp (D.W.large hn y)
  have h := (s.inverse_weight H.order).differentiated.limits analyticAt_const ht
  have hz := h.jetZero.mul hb (D.box.hits.eventually h.analytic) (D.box.hits.eventually s.differentiated.analytic)
  have h' := (s.normalize H.order).differentiated.limits H.analytic H.limit
  rw [Scales.normalize,div_eq_inv_mul] at h'
  exact H.nonzero (h'.vanishes hz)

theorem limits_of_jets (hb : D.box.JetBound f) :
    ∃ g, D.box.Converges f g ∧ D.box.Limits f g := by
  have ht : ∃ g, AnalyticAt ℝ g D.box.b ∧ D.box.Converges f g := by
    rcases s.differentiated.asymptotic with h | ⟨⟨H⟩⟩
    · exact ⟨fun _ => 0,analyticAt_const,h⟩
    rcases (s.order_of_jets H hb).eq_or_lt with he | hp
    · exact ⟨H.coeff,H.analytic,by simpa only [← he,Scales.normalize_zero] using H.limit⟩
    exact ⟨fun _ => 0,analyticAt_const,H.small hp⟩
  obtain ⟨g,hg,h⟩ := ht
  exact ⟨g,h,s.differentiated.limits hg h⟩

theorem bounded_of_jets (hb : D.box.JetBound f) : D.box.BoundedValues f :=
  bounded_of_limit (s.limits_of_jets hb).choose_spec.2.values

theorem limit_of_jets (hb : D.box.JetBound f) {c : ℝ} (ht : Tendsto (D.values f) atTop (𝓝 c)) :
    Tendsto f D.box.ranges (𝓝 c) := by
  obtain ⟨g,_,h⟩ := s.limits_of_jets hb
  rw [← tendsto_nhds_unique (h.values.comp D.box.hits) ht]
  exact h.values

end Hilbert16.Insertion.GraphRules.Signed

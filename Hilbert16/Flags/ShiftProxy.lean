module

public import Hilbert16.Flags.MobileState
public import Hilbert16.Flags.MotionRead

@[expose] public section

/-! Order detection on a computed graph using a linked graph
whose scales differ by represented displacements. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Box.GermRing Transfer
variable {α : Type} {D : System α} {B : Box}
  {G H : StateGraph D B} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {f : B.Scalar}

structure Approximates (G H : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) : Prop where
  linked : H.Linked bg
  offset : ∀ i, G.W.Z i - H.W.Z i ∈ (H.presented bg).ring
  small : ∀ i, Tendsto (G.W.Z i - H.W.Z i) B.nearby (𝓝 0)

theorem Linked.approximates (h : G.Linked bg) : G.Approximates G bg :=
  ⟨h,fun _ => by simp,fun _ => by rw [sub_self]; exact tendsto_const_nhds⟩

namespace Approximates
variable (P : G.Approximates H bg)
include P

def slide : G.chart.Slide H bg id where
  ambient := tendsto_id
  goes := tendsto_id
  index := id
  inc := strictMono_id
  dep i hi := (H.positive_iff _).mpr ((G.positive_iff i).mp hi)
  offset i := P.offset i.rev
  small i := P.small i.rev
  ordinary p := mem (P.linked.probe.presented_ordinary (p.analyticAt _))

theorem ring_le : G.chart.mobile.full ≤ (H.presented bg).full := by
  intro f hf
  refine closed (P := fun g => g ∈ G.chart.mobile.full) ?_ (fun _ h => Box.GermRing.analytic h)
    (fun _ h => partials h) hf
  exact fun _ h => (mem h) P.linked P.slide

theorem charge (a : Exponent (D.n+1)) : ∃ u, AnalyticAt ℝ u B.b ∧
    B.Converges (G.W.charge a - H.W.charge a) u := by
  let R := H.presented bg
  let v := fun i => G.W.Z i - H.W.Z i
  have he : G.W.charge a - H.W.charge a = ∑ i, ofLex a i • v i := by
    simp only [Scales.charge,v,smul_sub,Finset.sum_sub_distrib]
  let s := G.W.charge a - H.W.charge a
  have ht : Tendsto s B.ranges (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => ((P.small i).mono_left B.ranges_le_nearby).const_smul (ofLex a i))
    simp only [smul_zero,Finset.sum_const_zero] at h
    refine h.congr' (.of_forall fun w => ?_)
    simp only [s,he,Finset.sum_apply,Pi.smul_apply,v]
  have hs : s ∈ R.ring := by
    unfold s
    rw [he]
    exact R.ring.sum_mem (fun i _ => R.ring.mul_mem (R.constants (ofLex a i)) (P.offset i))
  obtain ⟨U,hU,hF⟩ := P.linked.probe.bounded_trim hs (Box.bounded_of_limit ht)
  exact ⟨_,(Complex.reCLM.analyticAt _).comp
    ((hU.analytic_center.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _)),P.linked.probe.core_limit hU.core hF⟩

theorem first (h : H.W.First f) : Nonempty (G.W.First f) := by
  obtain ⟨u,hu,ht⟩ := P.charge h.order
  refine ⟨⟨h.order,fun y => h.coeff y * Real.exp (u y),h.analytic.mul hu.rexp,?_,?_⟩⟩
  · intro he
    apply h.nonzero
    exact he.mono fun _ hx => (mul_eq_zero.mp hx).resolve_right (Real.exp_ne_zero _)
  filter_upwards [h.limit,ht] with y hy ht
  refine (hy.mul (Real.continuous_exp.continuousAt.tendsto.comp ht)).congr' (.of_forall fun w => ?_)
  change f w / Real.exp (-H.W.charge h.order w) * Real.exp (G.W.charge h.order w-H.W.charge h.order w)
    = f w / Real.exp (-G.W.charge h.order w)
  rw [Real.exp_sub,Real.exp_neg,Real.exp_neg]
  field_simp

theorem order (hf : f ∈ G.chart.mobile.ring) : f =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First f) := by
  rcases P.linked.probe.presented_order (hf P.linked P.slide) with he|⟨⟨h⟩⟩
  · exact Or.inl he
  exact Or.inr (P.first h)

theorem slope (hf : f ∈ G.chart.mobile.full) (hb : B.BoundedValues f) : BoundedSlope B.ranges f :=
  P.linked.slope (P.ring_le hf) hb

theorem core (hf : f ∈ G.chart.mobile.full) (hb : B.BoundedValues f) : Core B.ranges f :=
  P.linked.core (P.ring_le hf) hb

theorem inverse (hf : f ∈ G.chart.mobile.full) (hs : B.Stable f) : f⁻¹ ∈ G.chart.mobile.full := by
  obtain ⟨c,hc,ht⟩ := hs
  have hb := Box.bounded_slice (G := f) (ht.abs.eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨a,ha⟩ := P.linked.probe.bounded_limit (mem (P.ring_le hf)) hb
  have : B.slices.NeBot := by unfold Box.slices; infer_instance
  have he := tendsto_nhds_unique ht ((ha.mono_left B.ranges_le_nearby).comp (B.slice_limit B.b))
  exact Box.GermRing.inverse G.chart.mobile_operations hf ha (he ▸ hc)

end Approximates
end Hilbert16.Insertion.StateGraph


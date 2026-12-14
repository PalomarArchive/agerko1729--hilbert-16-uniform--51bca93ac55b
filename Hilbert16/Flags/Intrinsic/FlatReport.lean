module

public import Hilbert16.Flags.Intrinsic.Flat
public import Hilbert16.Flags.FreeSpan

@[expose] public section

/-! At an ordinary analytic state, every signed field has a
real leading term on the enlarged free chart. The positive order
of the normalized error gives an inverse terminal-scale saving. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.FlatState
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} (V : G.FlatState)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {f : B.Scalar}
include V

lemma saving {a : Exponent (D.n+1)} (ha : 0 < a) {c : ℝ} (hf : Tendsto f B.blurred (𝓝 c)) :
    ∀ᶠ w in B.blurred,|D.W.monomial a (V.phase w)*f w| ≤ (G.W.Z (Fin.last D.n) w)⁻¹ := by
  have ht := (D.thickScales.outgrows_last (neg_neg_of_pos ha) G.c).comp V.phase_target
  filter_upwards [ht.eventually_ge_atTop (|c|+1),hf.abs.eventually_le_const (lt_add_one _)] with w hw hf
  change _ ≤ D.W.monomial (-a) (V.phase w) / D.W.Z (Fin.last D.n) (V.phase w) at hw
  rw [V.terminal] at hw
  rw [abs_mul,abs_of_pos (D.W.pos _ _)]
  refine (mul_le_mul_of_nonneg_left (hf.trans hw) (D.W.pos _ _).le).trans_eq ?_
  rw [← mul_div_assoc,← Pi.mul_apply,← Scales.add,add_neg_cancel,Scales.one,Pi.one_apply,one_div]

lemma small (h : G.Linked bg) (hf : f ∈ (G.presented bg).ring) (hs : B.Small f) :
    ∃ g : B.Scalar,g =ᶠ[B.nearby] f ∧ (∀ᶠ w in B.blurred,AnalyticAt ℝ g w) ∧
      ∀ᶠ w in B.blurred,|g w| ≤ (G.W.Z (Fin.last D.n) w)⁻¹ := by
  rcases h.probe.presented_order hf with he|⟨⟨H⟩⟩
  · refine ⟨0,he.symm,.of_forall fun _ => analyticAt_const,?_⟩
    exact ((G.terminal_blur B.b).eventually_ge_atTop 0).mono fun _ h => by simpa using inv_nonneg.mpr h
  have ha : 0 < H.order := by
    rcases (H.nonneg (Box.bounded_of_limit hs.self_of_nhds)).eq_or_lt with he|hp
    · exfalso
      apply H.nonzero
      have hl := H.limit
      rw [←he,Scales.normalize_zero] at hl
      filter_upwards [hl,hs] with y hl hs
      exact tendsto_nhds_unique (hl.comp (B.hx.prodMk tendsto_const_nhds))
        (hs.comp (B.hx.prodMk tendsto_const_nhds))
    exact hp
  obtain ⟨g,he,hg,ht⟩ := V.finite h (Presented.normalize hf H.order) H.limit.self_of_nhds
  refine ⟨fun w => D.W.monomial H.order (V.phase w)*g w,?_,?_,V.saving ha ht⟩
  · filter_upwards [V.phase_eq,he] with w hv he
    rw [hv,he,Scales.normalize,Pi.div_apply,G.mono,comp_apply]
    exact mul_div_cancel₀ _ (D.W.pos _ _).ne'
  filter_upwards [V.phase_regular,hg] with w hw hg
  exact ((D.W.analytic_monomial (fun i => (D.spec i.rev).1 _) _).comp hw).mul hg

theorem seam (h : G.Linked bg) (hf : f ∈ (G.presented bg).ring) : f =ᶠ[B.nearby] 0 ∨ Nonempty (G.Seam f) := by
  rcases h.probe.presented_order hf with hz|⟨⟨H⟩⟩
  · exact .inl hz
  right
  let g := G.W.normalize H.order f - H.coeff ∘ Prod.snd
  have hg : g ∈ (G.presented bg).ring := (G.presented bg).ring.sub_mem (Presented.normalize hf _)
    (Box.GermRing.mem (h.probe.presented_ordinary H.analytic))
  have hs : B.Small g := by
    filter_upwards [H.limit,H.analytic.eventually_analyticAt] with y ht ha
    simpa only [g,Pi.sub_def,sub_self] using ht.sub (ha.continuousAt.tendsto.comp tendsto_snd)
  obtain ⟨k,he,ha,hb⟩ := V.small h hg hs
  refine ⟨⟨H.order,H.coeff,H.analytic,H.nonzero,k+H.coeff ∘ Prod.snd,?_,?_,?_⟩⟩
  · exact he.mono fun w hw => by simp [hw,g]
  · filter_upwards [ha,tendsto_snd.eventually H.analytic.eventually_analyticAt] with w ha hh
    exact ha.add (hh.comp analyticAt_snd)
  simpa only [Pi.add_apply,comp_apply,add_sub_cancel_right] using hb

theorem reports (h : G.Linked bg) : G.Reports (G.presented bg) :=
  fun hf => V.seam h (Box.GermRing.mem hf)

end Hilbert16.Insertion.StateGraph.FlatState

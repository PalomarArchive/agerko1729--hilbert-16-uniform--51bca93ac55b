module

public import Hilbert16.Flags.VerticalCover

@[expose] public section

/-! A parameter pivot can be read using the derivative of its
limiting real profile. No derivative information on the chart
projection itself is needed. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter
open Elimination Flags Layout Complexify Transfer
variable {α : Type} {D : System α} {B : Box} (P : Parameter) {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {u : B.Scalar}
  {F K : (P.box B).Scalar} {a : ℝ → ℝ}

lemma join_point (w : B.X × B.Y) (t : ℝ) :
    (P.graph G).pointAt (incline (P.box B).Y) Prod.snd (P.join B (w,t)) =
      Prod.map id (P.complexJoin B) (append (G.pointAt (incline B.Y) Prod.snd w,(t:ℂ))) :=
  Prod.ext rfl (P.complexJoin_eq _ _ _).symm

lemma background_join (i : Fin (D.n+1)) (w) :
    P.background G bg i (P.complexJoin B w) = bg i w.1 := congrArg (bg i) (P.complexJoin_fst B w)

def sectionAt (u : B.Scalar) (w : B.X × B.Y) := P.join B (w,u w)

variable (h : G.Linked bg)
    (hK : K ∈ ((P.graph G).presented (P.background G bg)).ring)
    (hb : Tendsto K (P.box B).ranges (𝓝 0))
    (hz : ∀ᶠ w in B.nearby, K (P.sectionAt u w) = 0)
    (hu : Tendsto u B.nearby (𝓝 P.c))
    (ha : ∀ᶠ t in 𝓝 P.c, Tendsto (fun w => K (P.join B (w,t))) B.ranges (𝓝 (a t)))
    (hd : deriv a P.c ≠ 0)
include h hK hb hz hu ha hd

theorem center :
    ∃ (V : Tree D.n (ComplexSpace B.Y × ℂ) (D.n+1)), D.M.LocalResolved (liftBG bg ℂ) (incline B.Y B.b,(P.c:ℂ)) V ∧
      ∃ s : D.M.CoreSolution bg (incline B.Y B.b) (P.c:ℂ) V.root V.centerValue,
        s.value ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ u := by
  let J := P.box B
  let x := incline B.Y B.b
  let y := incline J.Y J.b
  have hv := (P.linked G h).probe
  obtain ⟨U,hU,hF⟩ := hv.bounded_trim hK (Box.bounded_of_limit hb)
  have hr : P.complexJoin B (x,P.c) = y := P.complexJoin_eq _ _ _
  have h₀ : U.centerValue y = 0 := by
    have : J.ranges.NeBot := J.hits.neBot
    have ht := ((hU.core.at_base.2.2.comp hv.interior).congr' hF).mono_left J.ranges_le_nearby
    exact tendsto_nhds_unique ht (Complex.continuous_ofReal.continuousAt.tendsto.comp hb)
  let V := U.mapOrd (P.complexJoin B)
  have hV : D.M.LocalResolved (liftBG bg ℂ) (x,(P.c:ℂ)) V := by
    change D.M.LocalResolved _ y U at hU
    rw [← hr] at hU
    exact (hU.mapOrd (P.analytic_complexJoin B _)).change (.of_forall fun w i _ => P.background_join i w)
  have hc : V.centerValue = U.centerValue ∘ P.complexJoin B := Tree.mapOrd_center _ _
  let Q := fun t : ℂ => V.centerValue (x,t)
  have hQ : AnalyticAt ℂ Q P.c := hV.core.at_base.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have he : a =ᶠ[𝓝 P.c] (fun t : ℝ => (Q t).re) := by
    have hg := hv.core_limit hU.core hF
    have ht : Tendsto (fun t => (B.b,t)) (𝓝 P.c) (𝓝 J.b) := tendsto_const_nhds.prodMk_nhds tendsto_id
    have : B.ranges.NeBot := B.hits.neBot
    filter_upwards [ha,ht.eventually hg] with t ha hg
    have hv : Tendsto (fun w => P.join B (w,t)) B.ranges (J.free ×ˢ 𝓝 (B.b,t)) :=
      tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
    have he := tendsto_nhds_unique ha (hg.comp hv)
    rw [he]
    simp only [Q,hc,comp_apply,x,P.complexJoin_eq]
  have hn : deriv Q P.c ≠ 0 := by
    rw [he.deriv_eq,hQ.differentiableAt.hasDerivAt.real_of_complex.deriv] at hd
    exact fun he => hd (congrArg Complex.re he)
  obtain ⟨s⟩ := hV.core.solve (by rw [hc,comp_apply,hr,h₀]) hn
  refine ⟨V,hV,s,h.probe.core_select s (Complex.continuous_ofReal.continuousAt.tendsto.comp hu) ?_⟩
  filter_upwards [((P.join_nearby B).comp (tendsto_id.prodMk hu)).eventually hF,hz] with w he hz
  rw [show V = _ from rfl,Tree.mapOrd_root,comp_apply,comp_apply,← P.join_point]
  exact he.trans (congrArg Complex.ofReal hz)

theorem signed_section (hf : F ∈ ((P.graph G).presented (P.background G bg)).ring) :
    F ∘ P.sectionAt u ∈ (G.presented bg).ring := by
  obtain ⟨V,hV,s,hs⟩ := P.center h hK hb hz hu ha hd
  obtain ⟨U,J,hj,hU,hF⟩ := hf
  have he : D.M.LocalSigned (P.background G bg) (P.complexJoin B (incline B.Y B.b,(P.c:ℂ))) U := by
    rw [P.complexJoin_eq]
    exact ⟨J,hj,hU⟩
  have hU' : D.M.LocalSigned (liftBG bg ℂ) (incline B.Y B.b,(P.c:ℂ)) (U.mapOrd (P.complexJoin B)) :=
    (he.mapOrd (P.analytic_complexJoin B _)).change (.of_forall fun w i _ => P.background_join i w)
  obtain ⟨R,⟨W,hW,hR⟩,he⟩ := s.evaluate_signed hV hU'
  refine ⟨R,W,hW,hR,?_⟩
  filter_upwards [((P.join_nearby B).comp (tendsto_id.prodMk hu)).eventually hF,h.probe.interior.eventually he,hs] with w hF he hs
  change s.value (G.pointAt (incline B.Y) Prod.snd w) = (u w:ℂ) at hs
  rw [he,fiber,Tree.mapOrd_root,comp_apply,hs,← P.join_point]
  exact hF

end Hilbert16.Insertion.Parameter



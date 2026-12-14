module

public import Hilbert16.Flags.ReadTangent

@[expose] public section

/-! A real limit of a signed expression on a linked chart
controls its complex value on the padded trial cores. This
holds for every finite word of transverse derivatives. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar} {c : ℝ}
include h

theorem Linked.signed_limit (hs : D.M.TestSigned bg (incline B.Y B.b) F)
    (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) (ht : Tendsto f B.ranges (𝓝 c)) :
    Tendsto F (D.M.interiorFilter bg (incline B.Y B.b)) (𝓝 (c:ℂ)) := by
  obtain ⟨U,⟨J,hj,hU⟩,hu⟩ := hs.tree
  obtain ⟨r,hr,hj⟩ := Metric.mem_nhds_iff.mp hj
  have hk := Metric.ball_mem_nhds (incline B.Y B.b) hr
  have hz := hU.restrict hj
  have hv := h.probe.negative_development hk (convex_ball _ _).isPreconnected hz
    ((hu.comp_tendsto h.probe.interior).trans he) (Box.bounded_of_limit ht)
  have hd := hz.tree.interior_limit hv hk
  have ha : (powerFn (0:Exponent (D.n+1)) : Point D.n (ComplexSpace B.Y) → ℂ) = 1 := by simp [powerFn]
  rw [ha,div_one] at hd
  have hp := hd.congr' hu
  have hf := ((hp.comp h.probe.interior).congr' he).mono_left B.ranges_le_nearby
  have : B.ranges.NeBot := B.hits.neBot
  have he := tendsto_nhds_unique hf (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)
  rwa [he] at hp

theorem Linked.term_full (hs : D.M.TestTerm bg (incline B.Y B.b) F)
    (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) : f ∈ (G.presented bg).full := by
  let P := fun s : B.Scalar => ∃ H,D.M.TestTerm bg (incline B.Y B.b) H ∧ H ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ s
  refine closed (P := P) ?_ ?_ ?_ ⟨F,hs,he⟩
  · rintro _ ⟨H,ht,he⟩
    exact h.signed_member ht.signed he
  · rintro _ ⟨H,ht,he⟩
    exact h.signed_analytic ht.signed he
  rintro _ ⟨H,ht,he⟩ v
  exact ⟨_,ht.forced h.analytic (G.inputsCLM v),h.signed_derivative ht.signed he v⟩

theorem Linked.word_limit (hs : D.M.TestTerm bg (incline B.Y B.b) F)
    (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) (hb : B.BoundedValues f)
    (w : List (B.X × B.Y)) :
    ∃ c : ℝ,Tendsto (D.M.derivatives bg F (w.map G.inputsCLM))
      (D.M.interiorFilter bg (incline B.Y B.b)) (𝓝 (c:ℂ)) := by
  have hp : ∃ g : B.Scalar,B.BoundedValues g ∧
      D.M.derivatives bg F (w.map G.inputsCLM) ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ g := by
    induction w with
    | nil => exact ⟨f,hb,he⟩
    | cons v w ih =>
      obtain ⟨g,hb,hg⟩ := ih
      have hu := hs.derivatives h.analytic (w.map G.inputsCLM)
      obtain ⟨c,ht⟩ := h.partial_limit (h.term_full hu hg) hb v
      exact ⟨_,Box.bounded_of_limit ht,h.signed_derivative hu.signed hg v⟩
  obtain ⟨g,hb,hg⟩ := hp
  have ht := (hs.derivatives h.analytic (w.map G.inputsCLM)).signed
  obtain ⟨c,hc⟩ := h.probe.bounded_limit (h.signed_member ht hg) hb
  exact ⟨c,h.signed_limit ht hg (hc.mono_left B.ranges_le_nearby)⟩

theorem Linked.pivot_limit (hs : D.M.TestTerm bg (incline B.Y B.b) F)
    (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) {A : B.Axis} {u : A.rest.Scalar}
    (hr : A.RootGraph f u) :
    Tendsto F (D.M.interiorFilter bg (incline B.Y B.b)) (𝓝 0) ∧
      ∃ c : ℝ,c ≠ 0 ∧ Tendsto (D.M.forced bg (0,incline B.Y A.dir) F)
        (D.M.interiorFilter bg (incline B.Y B.b)) (𝓝 (c:ℂ)) := by
  obtain ⟨c,hc,ht⟩ := hr.derivative_limit ((h.signed_analytic hs.signed he).filter_mono B.ranges_le_nearby)
  have hv := h.signed_limit (hs.forced h.analytic _).signed (h.signed_derivative hs.signed he (0,A.dir))
    (ht.mono_left B.ranges_le_nearby)
  rw [G.inputsCLM_ord] at hv
  exact ⟨h.signed_limit hs.signed he hr.base,c,hc,hv⟩

end Hilbert16.Insertion.StateGraph

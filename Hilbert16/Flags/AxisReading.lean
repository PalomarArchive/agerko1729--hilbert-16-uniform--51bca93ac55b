module

public import Hilbert16.Flags.ZoneAgreement

@[expose] public section

/-! A real chart reading determines the receding axial reading
of every analytic representative. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {F G : Point n (ι → ℂ) → ℂ}

lemma LocalSigned.tested_core {D : Tree n (ι → ℂ) (n+1)} (h : L.LocalSigned bg (lift y) D) :
    L.TestSigned bg (lift y) D.root := by
  refine ⟨?_,D,h,.rfl⟩
  obtain ⟨J,hj,h⟩ := h
  exact h.interior_hol hj

omit [Fintype ι] in
lemma SameAxis.origin (h : L.SameAxis bg y F G) : F =ᶠ[L.originFilter y bg] G :=
  eventually_iSup.mpr fun B => h (L.forwardCenters y B)

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs

lemma ArcCenters.analytic_field (P : L.ArcCenters m B y)
    (hF : ∀ᶠ p in L.interiorFilter bg (lift y),AnalyticAt ℂ F p) :
    ∀ᶠ x in m,AnalyticAt ℂ (P.field bg F x) (P.base x) := by
  have hb : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  have ha := near_background hg ((analytic_lift y).continuousAt.tendsto.comp P.near)
  filter_upwards [ha,(P.interior hg hs).eventually hF,P.lower,P.far.eventually (L.holomorphic_strip B 0 0 (Fin.last n))]
    with x ha hf hu hd
  exact hf.comp_of_eq (L.jointPoint_analytic bg (b := fun _ _ => 0) ha (fun j _ => by
    simpa only [point_zero] using (hd _ hb _ hu 0 (by simp)).2.2 _ (Fin.le_last j))) rfl

theorem axis_of_incoming
    (hF : ∀ᶠ p in L.interiorFilter bg (lift y),AnalyticAt ℂ F p)
    (hG : ∀ᶠ p in L.interiorFilter bg (lift y),AnalyticAt ℂ G p)
    (hi : ∀ᶠ p in l ×ˢ 𝓝 y,∀ᶠ u : ℝ in 𝓝 0,F (L.jointPoint bg p.1 (u,lift p.2)) = G (L.jointPoint bg p.1 (u,lift p.2))) :
    L.SameAxis bg y F G := by
  intro β m B P
  have hf := (L.forwardCenters y |B|).analytic_field hg hs hF
  have hk := (L.forwardCenters y |B|).analytic_field hg hs hG
  obtain ⟨S,hS,V,hV,hu⟩ := mem_prod_iff.mp (hf.and hk)
  filter_upwards [(P.far.prodMk P.near).eventually hS,(P.far.prodMk P.near).eventually hi,P.lower] with x hS hi hl
  let H := fun u : ℝ => (F-G) (L.jointPoint bg (P.a x) (u,lift (P.val x)))
  have ha : AnalyticOnNhd ℝ H (Ici (-|B|)) := by
    intro u hh
    have hw := hu (show ((P.a x,P.val x),u) ∈ S ×ˢ V from ⟨hS,hV hh⟩)
    exact ((hw.1.sub hw.2).restrictScalars (𝕜 := ℝ)).comp_of_eq
      ((ofRealCLM.analyticAt _).prod analyticAt_const) rfl
  have he : H =ᶠ[𝓝 0] 0 := hi.mono fun _ h => sub_eq_zero.mpr h
  exact sub_eq_zero.mp (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici
    (neg_nonpos.mpr (abs_nonneg B)) he ((neg_le_neg (le_abs_self B)).trans hl))

end Hilbert16.Flags.Layout

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {F H : Point D.n (ComplexSpace B.Y) → ℂ}
include h

theorem Linked.axis (ht : G.AdmitsAnchors)
    (hF : ∀ᶠ p in D.M.interiorFilter bg (incline B.Y B.b),AnalyticAt ℂ F p)
    (hH : ∀ᶠ p in D.M.interiorFilter bg (incline B.Y B.b),AnalyticAt ℂ H p)
    (he : F ∘ G.testAt =ᶠ[B.nearby] H ∘ G.testAt) :
    D.M.SameAxis bg (realCoords B.Y B.b) F H := by
  have hi (c : ℂ) : D.M.incoming (realCoords B.Y B.b) bg (fun z => c*(F z-H z)) := by
    refine h.incoming ht (f := 0) ?_
    filter_upwards [he] with x hx
    change c*(F (G.testAt x)-H (G.testAt x)) = (0:ℂ)
    rw [show F (G.testAt x) = H (G.testAt x) from hx,sub_self,mul_zero]
  intro β m b P
  refine axis_of_incoming (y := realCoords B.Y B.b) h.analytic h.symmetric hF hH ?_ P
  filter_upwards [hi 1,hi I] with p hu hv
  filter_upwards [hu,hv] with u hu hv
  apply sub_eq_zero.mp
  exact Complex.ext (by simpa using hv) (by simpa using hu)

end Hilbert16.Insertion.StateGraph



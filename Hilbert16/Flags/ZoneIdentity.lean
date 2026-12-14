module

public import Hilbert16.Flags.DerivativeAgreement

@[expose] public section

/-! Real transverse readings extend to a whole zone
by continuation along vertical segments. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ} {L : Layout f l n}
  {A B U p : ℝ} {a : α} {b : Fin (n+1) → ℂ → ℂ}

lemma TestPath.vertical_identity (D : L.TestPath a b A B U p) {i : Fin (n+1)} {z : ℂ}
    {F G : ℂ → ℂ} (hz : z ∈ D.zone i)
    (ha : ∀ s ∈ D.zone i,s.re = z.re → AnalyticAt ℂ F s ∧ AnalyticAt ℂ G s)
    (he : ∀ᶠ u : ℝ in 𝓝 z.re,F u = G u) : F z = G z := by
  let W := Flags.point z.re '' Icc (-|z.im|) |z.im|
  have hc : IsPreconnected W := isPreconnected_Icc.image _ (fun t _ => (point_deriv _ t).continuousAt.continuousWithinAt)
  have h₀ : (z.re:ℂ) ∈ W := ⟨0,by simp,point_zero _⟩
  have h₁ : z ∈ W := ⟨z.im,abs_le.mp le_rfl,point_re_im z⟩
  have hh : ∀ s ∈ W,AnalyticAt ℂ F s ∧ AnalyticAt ℂ G s := by
    rintro _ ⟨u,hu,rfl⟩
    refine ha _ ?_ (point_re _ _)
    rw [D.zone_eq] at hz ⊢
    change -B ≤ _ ∧ _ ≤ _
    rw [point_re,point_im]
    exact ⟨hz.1,(abs_le.mpr hu).trans hz.2⟩
  have ht : Tendsto ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono self_mem_nhdsWithin fun _ h => ofReal_injective.ne h⟩
  have hf : AnalyticOnNhd ℂ F W := fun _ h => (hh _ h).1
  exact hf.eqOn_of_preconnected_of_frequently_eq (fun _ h => (hh _ h).2) hc h₀
    (ht.frequently ((he.filter_mono nhdsWithin_le_nhds).frequently)) h₁

variable (L) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (F G : Point n (ι → ℂ) → ℂ)

def SameAxis := ∀ {β : Type} {m : Filter β} {B : ℝ} (P : L.ArcCenters m B y),
  F ∘ P.center bg =ᶠ[m] G ∘ P.center bg

def Staged (k : ℕ) (A : ℝ) (J : Set (ι → ℂ)) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → ι → ℂ} {K : Set (ι → ℂ)}, T.Inputs bg J K ord →
      ∀ᶠ x in T.points k (T.zone (Fin.last n)),AnalyticAt ℂ F (T.point ord x)

def Continued := ∃ J ∈ 𝓝 (lift y),∃ k,∀ᶠ A in atTop,L.Staged bg F k A J

variable {L bg y F G}
theorem LocalSigned.continued {D : Tree n (ι → ℂ) (n+1)} (h : L.LocalSigned bg (lift y) D) : L.Continued bg y D.root := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨k,hk⟩ := h.tests
  refine ⟨J,hj,k,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  have he := (ha T hi).hol
  rw [T.delay_points,add_zero] at he
  exact he

theorem Continued.forced (h : L.Continued bg y F) (v : Point n (ι → ℂ))
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y)) :
    L.Continued bg y (L.forced bg v F) := by
  obtain ⟨J,hj,k,hk⟩ := h
  have hu : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → AnalyticAt ℂ (bg i) w :=
    ArcCenters.near_background hg tendsto_id
  refine ⟨_,inter_mem hj hu,k,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  filter_upwards [ha T (hi.mono inter_subset_left),(hi.band.higher (Fin.zero_le (Fin.last n))).mem.filter_mono (T.later (Nat.zero_le k))]
    with x hx hu
  exact L.forced_analytic bg v (hi.subset hu).2 hx

lemma SameAxis.germ (he : L.SameAxis bg y F G) {P : L.ArcCenters m B y} {φ : β → ℂ → ι → ℂ}
    (ha : P.Data φ) :
    ∀ᶠ x in m,∀ᶠ u : ℝ in 𝓝 (P.u x),L.onPath bg F (P.a x) (φ x) u = L.onPath bg G (P.a x) (φ x) u := by
  filter_upwards [hover.every.mp (he ha.nearby),ha.real] with x he hr
  filter_upwards [he,hr] with u he hr
  unfold onPath
  rw [← hr]
  exact he

end Hilbert16.Flags.Layout


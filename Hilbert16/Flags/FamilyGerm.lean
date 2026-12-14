module

public import Hilbert16.Flags.FamilyPull

@[expose] public section

/-! A common filter for asymptotic identities in a complex ordinary chart. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {X Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)

def ambient : Filter (Point n Y) where
  sets := {s | ∃ J ∈ 𝓝 y, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      ∀ᶠ x in T.points 0 (T.zone (Fin.last n)), T.point ord x ∈ s}
  univ_sets := ⟨univ,univ_mem,Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ _ => univ_mem⟩
  sets_of_superset := by
    rintro _ _ ⟨J,hJ,h⟩ ht
    refine ⟨J,hJ,?_⟩
    filter_upwards [h] with A h β m _ B U p T ord K hi
    exact (h T hi).mono fun _ hx => ht hx
  inter_sets := by
    rintro _ _ ⟨J,hJ,h⟩ ⟨K,hK,g⟩
    refine ⟨J ∩ K,inter_mem hJ hK,?_⟩
    filter_upwards [h,g] with A h g β m _ B U p T ord W hi
    exact (h T (hi.mono inter_subset_left)).and (g T (hi.mono inter_subset_right))

lemma ambient_snd : Tendsto Prod.snd (L.ambient bg y) (𝓝 y) := by
  intro s hs
  refine ⟨s,hs,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  exact (hi.band.higher (Fin.zero_le (Fin.last n))).mem.mono fun _ hx => hi.subset hx

variable [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {g : X → Y}

lemma ambient_map [CompleteSpace Y] (hg : AnalyticAt ℂ g x) :
    Tendsto (Prod.map id g) (L.ambient (fun i => bg i ∘ g) x) (L.ambient bg (g x)) := by
  rintro s ⟨J,hJ,h⟩
  let K := {x | AnalyticAt ℂ g x ∧ g x ∈ J}
  refine ⟨K,hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually hJ),?_⟩
  filter_upwards [h] with A h β m _ B U p T ord W hi
  exact h T (hi.compose (fun _ hx => hx.1) (fun _ hx => hx.2))

def append (z : Point n Y × X) : Point n (Y × X) := (z.1.1,z.1.2,z.2)

lemma ambient_append [LocallyCompactSpace X] (x : X) :
    Tendsto append ((L.ambient bg y) ×ˢ 𝓝 x) (L.ambient (fun i => bg i ∘ Prod.fst) (y,x)) := by
  rintro s ⟨U,hU,h⟩
  rw [nhds_prod_eq] at hU
  obtain ⟨J,hJ,K,hK,hU⟩ := mem_prod_iff.mp hU
  obtain ⟨S,hs,hS,hk⟩ := exists_compact_subset (isOpen_interior) (mem_interior_iff_mem_nhds.mpr hK)
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr ⟨x,interior_subset hS⟩
  have hu : J ×ˢ S ⊆ U := fun w hw => hU ⟨hw.1,interior_subset (hk hw.2)⟩
  have he : ∀ᶠ w in L.ambient bg y, ∀ t ∈ S, append (w,t) ∈ s := by
    refine ⟨J,hJ,?_⟩
    filter_upwards [h] with A h β m _ B U p T ord W hi
    exact (T.every_wide S (O := T.zone (Fin.last n))).mp (h _ ((hi.wide S hs).mono hu))
  exact mem_prod_iff.mpr ⟨_,he,_,mem_interior_iff_mem_nhds.mp hS,fun w hw => hw.1 _ hw.2⟩

variable {L bg y} [NormedSpace ℝ Y] {D : Tree n Y (n+1)} {J : Set Y} (h : L.Family bg J D)

include h

theorem Family.ambient_analytic (hj : J ∈ 𝓝 y) : ∀ᶠ x in L.ambient bg y, AnalyticAt ℂ D.root x :=
  ⟨J,hj,h.outer⟩

theorem Family.ambient_limit (hj : J ∈ 𝓝 y) : Tendsto D.root (L.ambient bg y) (𝓝 (D.centerValue y)) := by
  intro s hs
  let W := J ∩ D.centerValue ⁻¹' interior s
  have hm : W ∈ 𝓝 y := inter_mem hj ((h.analytic_center _ (mem_of_mem_nhds hj)).continuousAt.tendsto
    (interior_mem_nhds.mpr hs))
  refine ⟨W,hm,?_⟩
  filter_upwards [h.concentrates] with A hc β m _ B U p T ord K hi
  rw [eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro u hu
  have hh := (hi.band.higher (Fin.zero_le (Fin.last n))).mem.filter_mono hu
  obtain ⟨t,ht,ho⟩ := hi.band.compact.ultrafilter_le_nhds' (u.map ord) hh
  rw [← T.annulus_last] at hu
  have hc := (hc T (hi.mono inter_subset_left)).1 hu t ht ho
  exact le_principal_iff.mpr (hc.eventually (mem_interior_iff_mem_nhds.mp (hi.subset ht).2))

end Hilbert16.Flags.Layout


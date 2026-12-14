module

public import Hilbert16.Flags.CoreRecovery

@[expose] public section

/-! Staged complex cores retain all real neighborhood probes. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {X Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)

def interiorFilter : Filter (Point n Y) where
  sets := {s | ∃ J ∈ 𝓝 y, ∃ d, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      ∀ᶠ x in T.points d (T.core (Fin.last n) 1), T.point ord x ∈ s}
  univ_sets := ⟨univ,univ_mem,0,Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ _ => univ_mem⟩
  sets_of_superset := by
    rintro _ _ ⟨J,hJ,d,h⟩ ht
    refine ⟨J,hJ,d,?_⟩
    filter_upwards [h] with A h β m _ B U p T ord K hi
    exact (h T hi).mono fun _ hx => ht hx
  inter_sets := by
    rintro _ _ ⟨J,hJ,d,h⟩ ⟨K,hK,e,g⟩
    refine ⟨J ∩ K,inter_mem hJ hK,max d e,?_⟩
    filter_upwards [h,g] with A h g β m _ B U p T ord W hi
    exact ((h T (hi.mono inter_subset_left)).filter_mono (T.later (le_max_left _ _))).and
      ((g T (hi.mono inter_subset_right)).filter_mono (T.later (le_max_right _ _)))

lemma interiorFilter_le : L.interiorFilter bg y ≤ L.ambient bg y := by
  rintro s ⟨J,hJ,h⟩
  refine ⟨J,hJ,0,?_⟩
  filter_upwards [h] with A h β m _ B U p T ord K hi
  exact (h T hi).filter_mono (T.core_zone _ _ ⟨one_pos,le_rfl⟩)

lemma interiorFilter_snd : Tendsto Prod.snd (L.interiorFilter bg y) (𝓝 y) :=
  (L.ambient_snd bg y).mono_left (L.interiorFilter_le bg y)

variable [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {g : X → Y}

lemma interiorFilter_map [CompleteSpace Y] (hg : AnalyticAt ℂ g x) :
    Tendsto (Prod.map id g) (L.interiorFilter (fun i => bg i ∘ g) x) (L.interiorFilter bg (g x)) := by
  rintro s ⟨J,hJ,d,h⟩
  let K := {x | AnalyticAt ℂ g x ∧ g x ∈ J}
  refine ⟨K,hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually hJ),d,?_⟩
  filter_upwards [h] with A h β m _ B U p T ord W hi
  exact h T (hi.compose (fun _ hx => hx.1) (fun _ hx => hx.2))

lemma interiorFilter_append [LocallyCompactSpace X] (x : X) :
    Tendsto append ((L.interiorFilter bg y) ×ˢ 𝓝 x) (L.interiorFilter (fun i => bg i ∘ Prod.fst) (y,x)) := by
  rintro s ⟨U,hU,d,h⟩
  rw [nhds_prod_eq] at hU
  obtain ⟨J,hJ,K,hK,hU⟩ := mem_prod_iff.mp hU
  obtain ⟨S,hs,hS,hk⟩ := exists_compact_subset (isOpen_interior) (mem_interior_iff_mem_nhds.mpr hK)
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr ⟨x,interior_subset hS⟩
  have hu : J ×ˢ S ⊆ U := fun w hw => hU ⟨hw.1,interior_subset (hk hw.2)⟩
  have he : ∀ᶠ w in L.interiorFilter bg y, ∀ t ∈ S, append (w,t) ∈ s := by
    refine ⟨J,hJ,d,?_⟩
    filter_upwards [h] with A h β m _ B U p T ord W hi
    exact (T.every_wide S (O := T.core (Fin.last n) 1)).mp (h _ ((hi.wide S hs).mono hu))
  exact mem_prod_iff.mpr ⟨_,he,_,mem_interior_iff_mem_nhds.mp hS,fun w hw => hw.1 _ hw.2⟩

variable {L bg y} {D : Tree n Y (n+1)} {J : Set Y} {e : Exponent (n+1)}

omit [NormedAddCommGroup X] [NormedSpace ℂ X] in
lemma Certified.interior_residual (h : L.Certified bg J D le_rfl) (hv : D.Cleared J e) (hj : J ∈ 𝓝 y) :
    Tendsto (residualValue D e) (L.interiorFilter bg y) (𝓝 0) := by
  obtain ⟨d,hd⟩ := h.recovery hv
  intro s hs
  refine ⟨J,hj,d,?_⟩
  filter_upwards [hd] with A ha β m _ B U p T ord K hi
  exact (ha T hi).eventually hs

omit [NormedAddCommGroup X] [NormedSpace ℂ X] in
theorem Certified.interior_limit (h : L.Certified bg J D le_rfl) (hv : D.Cleared J e) (hj : J ∈ 𝓝 y) :
    Tendsto (D.root / powerFn e) (L.interiorFilter bg y) (𝓝 (D.array e.toList y)) := by
  have ht := (h.legal.analytic_array e.toList _ (mem_of_mem_nhds hj)).continuousAt.tendsto.comp (L.interiorFilter_snd bg y)
  have hu := (h.interior_residual hv hj).add ht
  rw [zero_add] at hu
  exact hu.congr' (.of_forall fun _ => sub_add_cancel _ _)

end Hilbert16.Flags.Layout


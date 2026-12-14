module

public import Hilbert16.Flags.SystemFamily
public import Hilbert16.Flags.GraphCenter

@[expose] public section

/-! Independent ordinary coordinates of a tested function need not coincide
with the layout coordinates. Only their triangular backgrounds must agree. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
variable {α β γ : Type*} {l : Filter α} {m : Filter β} {k : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p) {r : γ → β}

def reindex (hr : Tendsto r k m) : L.Moving k A B U p where
  a := T.a ∘ r
  b := T.b ∘ r
  D v := T.D (r v)
  M := T.M
  N := T.N
  common v := T.common (r v)
  d := T.d ∘ r
  start v := T.start (r v)
  large i := (T.large i).comp hr
  gaps i j h := (T.gaps i j h).comp hr

end Hilbert16.Flags.Layout.Moving

namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α X Y : Type} (C : System α) {ξ : X → Y} {bg : Fin (C.n+1) → Y → ℂ}
  [TopologicalSpace X] {z : C.box.Y} {y : X} {J : Set X}

def linked (ξ : X → Y) (bg : Fin (C.n+1) → Y → ℂ) (x : Space C.f × X) :=
  ∀ j, C.M.dep j → bg j (ξ x.2) = C.bg j x.1.2

def pinned (ξ : X → Y) (bg : Fin (C.n+1) → Y → ℂ) (z : C.box.Y) (y : X) :=
  ((C.box.free ×ˢ 𝓝 z).bind 𝓝 ×ˢ 𝓝 y) ⊓ 𝓟 {x | C.linked ξ bg x}

def pinSites (ξ : X → Y) (bg : Fin (C.n+1) → Y → ℂ) (z : C.box.Y) (y : X) :=
  (C.around z ×ˢ 𝓝 y) ⊓ 𝓟 ((Prod.map Prod.snd id) ⁻¹' {x | C.linked ξ bg x})

lemma pinned_eq : C.pinned ξ bg z y = map (Prod.map Prod.snd id) (C.pinSites ξ bg z y) := by
  rw [pinned,pinSites,map_inf_principal_preimage,← prod_map_left,C.map_site]

def sensed (ξ : X → Y) (x : Space C.f × X) : Point C.n Y := (fun i => (C.W.Z i.rev x.1:ℂ),ξ x.2)
def pinOrd (ξ : X → Y) (w : (C.Site × X) × ℂ) := ξ w.1.2

variable [LocallyCompactSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem pin_probe (hj : J ∈ 𝓝 y) (hc : ContinuousOn ξ J)
    (m : Ultrafilter (C.Site × X)) (hm : (m : Filter (C.Site × X)) ≤ C.pinSites ξ bg z y)
    (d : ℕ) :
    ∀ᶠ A in atTop, ∃ (B : ℝ) (T : C.M.Moving (m : Filter (C.Site × X)) A B 2 2) (K : Set Y),
      T.Inputs bg (ξ '' J) K (C.pinOrd ξ) ∧ Tendsto (C.pinOrd ξ) (T.points 0 (T.zone 0)) (𝓝 (ξ y)) ∧
      (∀ᶠ w in (m : Filter (C.Site × X)), T.point (C.pinOrd ξ) (w,0) = C.sensed ξ (w.1.2,w.2)) ∧
      (∀ w, T.stage d w ≤ 0) ∧
      ∀ᶠ w in (m : Filter (C.Site × X)), ∀ i, (T.D w).scale i 0 = C.W.Z i.rev w.1.2 := by
  have hu : Tendsto Prod.fst (m : Filter (C.Site × X)) (C.around z) := tendsto_fst.mono_left (hm.trans inf_le_left)
  have hv : Tendsto Prod.snd (m : Filter (C.Site × X)) (𝓝 y) := tendsto_snd.mono_left (hm.trans inf_le_left)
  have hl : ∀ᶠ w in (m : Filter (C.Site × X)), C.linked ξ bg (w.1.2,w.2) := le_principal_iff.mp (hm.trans inf_le_right)
  obtain ⟨M,hM⟩ := C.M.exists_fixed
  filter_upwards [eventually_ge_atTop M] with A hA
  let B := 10*(d:ℝ)+1
  let u := m.map Prod.fst
  have hproj : Tendsto Prod.fst (m : Filter (C.Site × X)) (u : Filter C.Site) := tendsto_map
  obtain ⟨T',hs,he,hd⟩ := C.near_tests (m := u) hu hM hA (B := B) (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩ d le_rfl
  let T := T'.reindex hproj
  obtain ⟨W,hW,hW',hw⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hj)
  have hw' := hw.trans interior_subset
  obtain ⟨P,hP⟩ := C.ordinary_holo z B
  have ho := ((C.ordinaryAround z).comp hu).eventually hP
  have ht := hv.comp (T.anchor 0 (T.zone 0))
  have hz := ht.eventually (mem_interior_iff_mem_nhds.mp hW')
  refine ⟨B,T,ξ '' W,?_,(hc.continuousAt hj).tendsto.comp ht,?_,fun w => hs w.1,hproj.eventually hd⟩
  · refine ⟨image_mono hw',⟨hW.image_of_continuousOn (hc.mono hw'),
      hz.mono (fun _ hw => mem_image_of_mem _ hw),Eventually.of_forall fun w =>
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ξ w.1.2) w.2)⟩,?_,P,?_⟩
    · filter_upwards [(T.anchor _ _).eventually hl,(T.anchor _ _).eventually (hproj.eventually he)] with w hl he i hi
      change _ = T'.b w.1.1 i w.2
      rw [he]
      exact hl _ hi
    filter_upwards [hproj.eventually he,ho] with w he ho
    change C.M.Holo B P (T'.b w.1)
    rw [he]
    exact ho.on_smaller (by linarith)
  filter_upwards [hproj.eventually hd] with w hd
  refine Prod.ext (funext fun i => ?_) rfl
  exact ((T'.D w.1).scale_ray _ ((T'.back d w.1).le.trans (hs w.1))).trans (congrArg Complex.ofReal (hd i))

end Hilbert16.Insertion.System


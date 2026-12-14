module

public import Hilbert16.Flags.FamilyGerm
public import Hilbert16.Flags.SystemOrder

@[expose] public section

/-! Full real neighborhoods are admissible for identities of transfer germs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (C : System α) {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {y : C.box.Y}

structure Slice (ξ : C.box.Y → Y) (bg : Fin (C.n+1) → Y → ℂ) (y : C.box.Y) : Prop where
  analytic : AnalyticAt ℝ ξ y
  background : ∀ᶠ w in 𝓝 y, ∀ i, C.M.dep i → bg i (ξ w) = C.bg i w

variable {C} [CompleteSpace Y]

theorem Slice.ambient (h : C.Slice ξ bg y) :
    Tendsto (C.pointAt ξ) ((C.box.free ×ˢ 𝓝 y).bind 𝓝) (C.M.ambient bg (ξ y)) := by
  rintro s ⟨J,hJ,hA⟩
  change ∀ᶠ w in (C.box.free ×ˢ 𝓝 y).bind 𝓝, C.pointAt ξ w ∈ s
  rw [← C.map_site y,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨M,hM⟩ := C.M.exists_fixed
  obtain ⟨A,ha,hA⟩ := ((eventually_ge_atTop M).and hA).exists
  obtain ⟨T,hs,he,hc⟩ := C.near_tests hm hM ha (B := 1) (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩ 0 (by norm_num)
  have ht := (h.analytic.continuousAt.tendsto.eventually hJ).and (h.analytic.eventually_analyticAt.and h.background)
  obtain ⟨W,hW,hW',hj⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr ht)
  have hw := hj.trans interior_subset
  obtain ⟨P,hP⟩ := C.ordinary_holo y 1
  have ho := (C.ordinaryAround y).mono_left hm
  have hy : Tendsto (fun w : C.Site × ℂ => w.1.2.2) (T.points 0 (T.zone 0)) (𝓝 y) :=
    (tendsto_snd.comp ho).comp (T.anchor _ _)
  have hz := hy.eventually (mem_interior_iff_mem_nhds.mp hW')
  have hi : T.Inputs bg J (ξ '' W) (C.ordAt ξ) := by
    refine ⟨image_subset_iff.mpr (fun _ ht => (hw ht).1),
      ⟨hW.image_of_continuousOn (fun _ ht => (hw ht).2.1.continuousAt.continuousWithinAt),
        hz.mono (fun _ ht => mem_image_of_mem _ ht),Eventually.of_forall fun w =>
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ξ w.1.2.2) w.2)⟩,?_,P,?_⟩
    · filter_upwards [hz,(T.anchor _ _).eventually he] with w ht he i hi
      rw [he]
      exact (hw ht).2.2 _ hi
    filter_upwards [he,ho.eventually hP] with w he hP
    rw [he]
    exact hP.on_smaller (by linarith)
  apply le_principal_iff.mpr
  filter_upwards [hc,T.every.mp (hA T hi)] with w hc ha
  have hh := (T.back 0 w).le.trans (hs w)
  have he : T.point (C.ordAt ξ) (w,0) = C.pointAt ξ w.2 := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact ((T.D w).scale_ray _ hh).trans (congrArg Complex.ofReal (hc i))
  change C.pointAt ξ w.2 ∈ s
  rw [← he]
  exact ha 0 ((T.D w).ray_zone _ hh) (hs w)

theorem Slice.reading (h : C.Slice ξ bg C.box.b) {J : Set Y} (hj : J ∈ 𝓝 (ξ C.box.b))
    {D : Tree C.n Y (C.n+1)} (hd : C.M.Family bg J D) : ∃ W, C.Reading ξ bg W D := by
  have ht := (h.analytic.continuousAt.tendsto.eventually hj).and (h.analytic.eventually_analyticAt.and h.background)
  obtain ⟨r,hr,hj⟩ := Metric.mem_nhds_iff.mp ht
  have hu := hd.restrict (image_subset_iff.mpr (fun _ hx => (hj hx).1))
  exact ⟨_,Metric.isOpen_ball,(convex_ball _ _).isPreconnected,Metric.mem_ball_self hr,
    fun _ hx => (hj hx).2.1,fun _ hx => (hj hx).2.2,hu.tree,hu.holo⟩

end Hilbert16.Insertion.System




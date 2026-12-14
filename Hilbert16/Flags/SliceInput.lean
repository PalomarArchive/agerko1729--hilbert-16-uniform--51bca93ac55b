module

public import Hilbert16.Flags.RealizationRing
public import Hilbert16.Flags.FeedAtom

@[expose] public section

/-!
# Center limits of analytic inputs

Convergence on the successive outer bands gives both compact
control for substitution and convergence in the real flag chart.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Flagged.SliceMap
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} {C : Flagged x}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (S : C.SliceMap Y) {D : Tree C.n Y (C.n+1)} {g f : C.box.Scalar}

structure Input (D : Tree C.n Y (C.n+1)) (g : C.box.Scalar) : Prop extends S.Represents D g where
  clean : D.Clean
  concentrates : ∃ J ∈ 𝓝 C.box.b, ∀ᶠ A in atTop, C.layout.ConcentratesAll A S.bg (S.lift '' J) D le_rfl

theorem input_atom {e : Exponent (C.n+1)} (he : 0 ≤ e) {a : Y → ℂ} {b : C.box.Y → ℝ}
    (ha : AnalyticAt ℂ a (S.lift C.box.b)) (hv : ∀ᶠ y in 𝓝 C.box.b, a (S.lift y) = b y) :
    S.Input (Tree.atom le_rfl e a) (C.weights.monomial e * (b ∘ Prod.snd)) := by
  refine ⟨S.atom e ha hv,Tree.clean_atom _ he a,?_⟩
  let J := {y | AnalyticAt ℂ a (S.lift y)}
  have hj : J ∈ 𝓝 C.box.b := S.analytic.self_of_nhds.continuousAt.eventually ha.eventually_analyticAt
  exact ⟨J,hj,concentrates_atom _ he (by rintro _ ⟨_,hy,rfl⟩; exact hy.continuousAt)⟩

variable {S}

lemma Input.congr (h : S.Input D g) (he : g =ᶠ[C.box.nearby] f) : S.Input D f :=
  ⟨h.toRepresents.congr he,h.clean,h.concentrates⟩

lemma Input.site_limit (h : S.Input D g) (m : Ultrafilter C.Site)
    (hm : (m : Filter C.Site) ≤ C.around C.box.b) :
    Tendsto (fun w : C.Site => D.root (C.pointAt S.lift w.2)) m (𝓝 (D.centerValue (S.lift C.box.b))) := by
  obtain ⟨J,hj,hc⟩ := h.concentrates
  obtain ⟨M,hM⟩ := C.layout.exists_fixed
  obtain ⟨A,hA,hc⟩ := ((eventually_ge_atTop M).and hc).exists
  obtain ⟨T,hs,he,ht⟩ := C.near_tests hm hM hA (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩
  obtain ⟨W,hW,hW',hw⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hj (inter_mem S.analytic S.background)))
  have hp := hw.trans interior_subset
  obtain ⟨P,hP⟩ := C.ordinary_holo C.box.b 1
  let ord := fun w : C.Site × ℂ => S.lift w.1.2.2
  have ho := (C.ordinaryAround C.box.b).mono_left hm
  have hv : Tendsto (fun w : C.Site × ℂ => w.1.2.2) (T.points 0 (T.zone 0)) (𝓝 C.box.b) :=
    (tendsto_snd.comp ho).comp (T.anchor _ _)
  have hz := hv.eventually (mem_interior_iff_mem_nhds.mp hW')
  have hL : ContinuousOn S.lift W := fun _ hy => (hp hy).2.1.continuousAt.continuousWithinAt
  have hi : T.Inputs S.bg (S.lift '' J) (S.lift '' W) ord := by
    refine ⟨image_mono (fun _ hy => (hp hy).1),⟨hW.image_of_continuousOn hL,
      hz.mono (fun _ hx => mem_image_of_mem _ hx),Eventually.of_forall fun w =>
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => S.lift w.1.2.2) w.2)⟩,?_,P,?_⟩
    · filter_upwards [hz,(T.anchor _ _).eventually he] with w hw he i hi
      rw [he]
      exact (hp hw).2.2 w.1.1 _ hi
    filter_upwards [he,ho.eventually hP] with w he hP
    rw [he]
    exact hP.on_smaller (by norm_num)
  have ho' : Tendsto ord (T.points 0 (T.zone (Fin.last C.n))) (𝓝 (S.lift C.box.b)) :=
    (S.analytic.self_of_nhds.continuousAt.tendsto.comp hv).mono_left (T.zone_le (Fin.zero_le _) _)
  have hl := (hc T hi).1 (show T.points 0 (T.zone (Fin.last C.n)) ≤ T.points 0 (T.annulus (Fin.last C.n)) by rw [T.annulus_last]) _ (mem_image_of_mem _ (interior_subset hW')) ho'
  have h₀ : Tendsto (fun w : C.Site => (w,(0:ℂ))) m (T.points 0 (T.zone (Fin.last C.n))) := by
    refine tendsto_def.mpr fun U hU => ?_
    filter_upwards [T.every.mp hU] with w hw
    exact hw 0 ((T.D w).ray_zone _ ((T.back 0 w).le.trans (hs w))) (hs w)
  refine (hl.comp h₀).congr' ?_
  filter_upwards [ht] with w ht
  have he : T.point ord (w,0) = C.pointAt S.lift w.2 := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact ((T.D w).scale_ray _ ((T.back 0 w).le.trans (hs w))).trans (congrArg Complex.ofReal (ht i))
  exact congrArg D.root he

theorem Input.limit (h : S.Input D g) :
    Tendsto (fun w => (g w:ℂ)) C.box.nearby (𝓝 (D.centerValue (S.lift C.box.b))) := by
  refine Tendsto.congr' h.value ?_
  rw [Box.nearby,Box.ranges,← C.map_site,tendsto_map'_iff,Tendsto,map_le_iff_le_comap]
  exact le_iff_ultrafilter.mpr fun m hm => map_le_iff_le_comap.mp (h.site_limit m hm)

theorem Input.real_limit (h : S.Input D g) :
    (D.centerValue (S.lift C.box.b)).im = 0 ∧
    Tendsto g C.box.nearby (𝓝 (D.centerValue (S.lift C.box.b)).re) := by
  have : C.box.nearby.NeBot := (C.box.hits.mono_right C.box.ranges_le_nearby).neBot
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp h.limit) tendsto_const_nhds,
    Complex.continuous_re.continuousAt.tendsto.comp h.limit⟩

end Hilbert16.Elimination.Flagged.SliceMap


module

public import Hilbert16.Flags.NearTargets
public import Hilbert16.Flags.RegularOrder
public import Hilbert16.Transfer.Tree.Resolved

@[expose] public section

/-!
# Exact local identity for a null transfer tree

All ultrafilters on the neighboring inputs admit tests for the
same ordered layout. Therefore the outer holomorphic function
vanishes on open neighborhoods, including those of the late hits.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Gluing
variable {α : Type*} {β Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)} {ord : β × ℂ → Y}

theorem FitsAll.null_origin (hf : L.FitsAll A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) (hh : L.HoloAll A bg J D.root) (hn : D.Null J)
    (hs : ∀ᶠ x in m, T.stage 0 x ≤ 0) :
    ∀ᶠ x in m, T.eval ord D.root (x,0) = 0 := by
  let R := T.bands ord J D
  have he := (T.match_bands D J ord).root
  have hr := (hf T hi).regular
  have ha := hh T hi
  rw [← he] at hr ha ⊢
  filter_upwards [hf.expands hl hi,hr.fixed,T.fixed ha,T.every.mp ha,hs] with x he hr ha ha' hs
  have hz : AnalyticOnNhd ℝ (fun t : ℝ => (R x).band [] t) (Ici 0) := by
    intro u hu
    have ht := hs.trans hu
    have h := ha' (u:ℂ) ((T.D x).ray_zone _ ((T.back 0 _).le.trans ht)) ht
    exact (h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt u)
  let P := T.D x
  obtain ⟨S,X,hS,hhol,hq,hp,hu,hX,hfront,hin⟩ := P.root_setting ha hr.growth
  let H := P.root (R x) trivial (TestPath.Regular.of_hol ha hr.growth)
  have h₀ : (P.chart (R x)).ZeroAt H := Tree.null_bands hn (fun z => T.point ord (x,z))
  have h₁ := (P.chart (R x)).root_zero he.allOrders h₀ S hhol hq hp
    (hu.mono fun _ hu => ⟨congrFun hS _,hu.2.trans (le_add_of_nonneg_right zero_le_one)⟩) hX hfront hin
  have h₂ : ∀ᶠ u : ℝ in atTop, (R x).band [] u = 0 :=
    hu.mono fun _ hu => (congrFun hS _).symm.trans (h₁ hu.1)
  exact Continuation.zero_on_interval isPreconnected_Ici (eventually_ge_atTop 0) hz h₂ (mem_Ici.mpr le_rfl)

end Hilbert16.Flags.Layout

namespace Hilbert16.Elimination.Flagged
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} {C : Flagged x}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {J : Set C.box.Y}
  {D : Tree C.n Y (C.n+1)} {g : C.box.Scalar} {y : C.box.Y}
  (h : C.Reading ξ bg J D g)
include h

omit [IsScalarTower ℝ ℂ Y] in
lemma Reading.null_site (hn : D.Null (ξ '' J)) (hy : y ∈ J)
    (m : Ultrafilter C.Site) (hm : (m : Filter C.Site) ≤ C.around y) :
    ∀ᶠ w in (m : Filter C.Site), D.root (C.pointAt ξ w.2) = 0 := by
  obtain ⟨M,hM⟩ := C.layout.exists_fixed
  obtain ⟨A,hA,hf,hh⟩ := ((eventually_ge_atTop M).and (h.tree.fits.and h.holo)).exists
  obtain ⟨T,hs,he,hc⟩ := C.near_tests hm hM hA (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩
  obtain ⟨W,hW,hW',hj⟩ := exists_compact_subset h.isOpen hy
  obtain ⟨P,hP⟩ := C.ordinary_holo y 1
  let ord := fun w : C.Site × ℂ => ξ w.1.2.2
  have ho := (C.ordinaryAround y).mono_left hm
  have ht : Tendsto (fun w : C.Site × ℂ => w.1.2.2) (T.points 0 (T.zone 0)) (𝓝 y) :=
    (tendsto_snd.comp ho).comp (T.anchor _ _)
  have hz := ht.eventually (mem_interior_iff_mem_nhds.mp hW')
  have hi : T.Inputs bg (ξ '' J) (ξ '' W) ord := by
    refine ⟨image_mono hj,⟨hW.image_of_continuousOn (h.analytic.continuousOn.mono hj),
      hz.mono (fun _ hw => mem_image_of_mem _ hw),Eventually.of_forall fun w =>
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ξ w.1.2.2) w.2)⟩,?_,P,?_⟩
    · filter_upwards [hz,(T.anchor _ _).eventually he] with w hw he i hi
      rw [he]
      exact h.background (C.ordinaryAt w.1) (hj hw) _ hi
    filter_upwards [he,ho.eventually hP] with w he hP
    rw [he]
    exact hP.on_smaller (by norm_num)
  filter_upwards [hc,hf.null_origin h.tree.legal hi hh hn (Eventually.of_forall hs)] with w hc hv
  have he : T.point ord (w,0) = C.pointAt ξ w.2 := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact ((T.D w).scale_ray _ ((T.back 0 w).le.trans (hs w))).trans (congrArg Complex.ofReal (hc i))
  change D.root (C.pointAt ξ w.2) = 0
  rw [← he]
  exact hv

omit [IsScalarTower ℝ ℂ Y] in
theorem Reading.null_near (hn : D.Null (ξ '' J)) (hy : y ∈ J) :
    ∀ᶠ w in (C.box.free ×ˢ 𝓝 y).bind 𝓝, D.root (C.pointAt ξ w) = 0 := by
  have he : {w : C.Site | D.root (C.pointAt ξ w.2) = 0} ∈ C.around y := by
    rw [← le_principal_iff,le_iff_ultrafilter]
    exact fun m hm => le_principal_iff.mpr (h.null_site hn hy m hm)
  rw [← C.map_site y,eventually_map]
  exact he

omit [IsScalarTower ℝ ℂ Y] in
theorem Reading.null_identical (hn : D.Null (ξ '' J))
    (hv : ∀ᶠ i in atTop, ∀ᶠ w in 𝓝 (C.box.atHit i), D.root (C.pointAt ξ w) = g w) :
    C.box.Identical g := by
  filter_upwards [C.box.hits.eventually (eventually_bind.mp (h.null_near hn h.mem)),hv] with i hi hv
  filter_upwards [hi,hv] with w hw he
  exact Complex.ofReal_eq_zero.mp (he.symm.trans hw)

theorem Reading.first_of_nonnull (hn : ¬ D.Null (ξ '' J)) : Nonempty (C.weights.First g) := by
  obtain ⟨v,f,d,hf,ha,_,⟨y,hy,rfl⟩,hne⟩ := h.tree.legal.first hn h.diagonal
  let a := fun y => (f (ξ y)).re
  have hh : AnalyticOnNhd ℝ a J := fun y hy =>
    (Complex.reCLM.analyticAt _).comp (((ha _ (mem_image_of_mem _ hy)).restrictScalars (𝕜 := ℝ)).comp (h.analytic _ hy))
  have ht y (hy : y ∈ J) := h.normalized hf hy (ha _ (mem_image_of_mem _ hy)).continuousAt
  have hb : ¬ a =ᶠ[𝓝 C.box.b] 0 := by
    intro hz
    have he := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero h.conn h.mem hz hy
    exact hne (Complex.ext he (ht _ hy).1)
  refine ⟨⟨v,a,hh _ h.mem,hb,?_⟩⟩
  filter_upwards [h.isOpen.mem_nhds h.mem] with y hy
  exact (ht _ hy).2

theorem Reading.identity_or_first
    (hv : ∀ᶠ i in atTop, ∀ᶠ w in 𝓝 (C.box.atHit i), D.root (C.pointAt ξ w) = g w) :
    C.box.Identical g ∨ Nonempty (C.weights.First g) := by
  by_cases hn : D.Null (ξ '' J)
  · exact Or.inl (h.null_identical hn hv)
  exact Or.inr (h.first_of_nonnull hn)

theorem Reading.nearby_or_first (hv : ∀ᶠ w in C.box.nearby, D.root (C.pointAt ξ w) = g w) :
    g =ᶠ[C.box.nearby] 0 ∨ Nonempty (C.weights.First g) := by
  by_cases hn : D.Null (ξ '' J)
  · left
    filter_upwards [h.null_near hn h.mem,hv] with w hw he
    exact Complex.ofReal_eq_zero.mp (he.symm.trans hw)
  exact Or.inr (h.first_of_nonnull hn)

end Hilbert16.Elimination.Flagged

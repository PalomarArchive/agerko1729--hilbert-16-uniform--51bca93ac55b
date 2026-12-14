module

public import Hilbert16.Flags.SystemTests
public import Hilbert16.Flags.SliceOrder

@[expose] public section

/-! Analytic transfer tests on full neighborhoods in an independent chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (C : System α) {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {J : Set C.box.Y}
  {D : Tree C.n Y (C.n+1)} {g : C.box.Scalar} {y : C.box.Y}

def pointAt (ξ : C.box.Y → Y) (w : C.box.X × C.box.Y) : Point C.n Y :=
  (fun i => (C.W.Z i.rev w:ℂ),ξ w.2)

structure Reading (ξ : C.box.Y → Y) (bg : Fin (C.n+1) → Y → ℂ) (J : Set C.box.Y)
    (D : Tree C.n Y (C.n+1)) : Prop where
  isOpen : IsOpen J
  conn : IsPreconnected J
  mem : C.box.b ∈ J
  analytic : AnalyticOnNhd ℝ ξ J
  background : ∀ y ∈ J, ∀ i, C.M.dep i → bg i (ξ y) = C.bg i y
  tree : C.M.Certified bg (ξ '' J) D le_rfl
  holo : ∀ᶠ A in atTop, C.M.HoloAll A bg (ξ '' J) D.root

def ordAt (ξ : C.box.Y → Y) (w : C.Site × ℂ) := ξ w.1.2.2

variable {C} (h : C.Reading ξ bg J D)
include h

lemma Reading.probe (hy : y ∈ J) (m : Ultrafilter C.Site) (hm : (m : Filter C.Site) ≤ C.around y)
    (d : ℕ) :
    ∃ (A B : ℝ) (T : C.M.Moving (m : Filter C.Site) A B 2 2) (K : Set Y),
      C.M.FitsAll A bg (ξ '' J) D le_rfl ∧ C.M.HoloAll A bg (ξ '' J) D.root ∧
      T.Inputs bg (ξ '' J) K (C.ordAt ξ) ∧ Tendsto (C.ordAt ξ) (T.points 0 (T.zone 0)) (𝓝 (ξ y)) ∧
      (∀ᶠ w in (m : Filter C.Site), T.eval (C.ordAt ξ) D.root (w,0) = D.root (C.pointAt ξ w.2)) ∧
      (∀ w, T.stage d w ≤ 0) ∧
      ∀ᶠ w in (m : Filter C.Site), ∀ i, (T.D w).scale i 0 = C.W.Z i.rev w.2 := by
  obtain ⟨M,hM⟩ := C.M.exists_fixed
  obtain ⟨A,hA,hf,hh⟩ := ((eventually_ge_atTop M).and (h.tree.fits.and h.holo)).exists
  let B := 10*(d:ℝ)+1
  obtain ⟨T,hs,he,hc⟩ := C.near_tests hm hM hA (B := B) (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩ d le_rfl
  obtain ⟨W,hW,hW',hj⟩ := exists_compact_subset h.isOpen hy
  obtain ⟨P,hP⟩ := C.ordinary_holo y B
  have ho := (C.ordinaryAround y).mono_left hm
  have ht : Tendsto (fun w : C.Site × ℂ => w.1.2.2) (T.points 0 (T.zone 0)) (𝓝 y) :=
    (tendsto_snd.comp ho).comp (T.anchor _ _)
  have hz := ht.eventually (mem_interior_iff_mem_nhds.mp hW')
  refine ⟨A,B,T,ξ '' W,hf,hh,?_,(h.analytic _ hy).continuousAt.tendsto.comp ht,?_,hs,hc⟩
  · refine ⟨image_mono hj,⟨hW.image_of_continuousOn (h.analytic.continuousOn.mono hj),
      hz.mono (fun _ hw => mem_image_of_mem _ hw),Eventually.of_forall fun w =>
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ξ w.1.2.2) w.2)⟩,?_,P,?_⟩
    · filter_upwards [hz,(T.anchor _ _).eventually he] with w hw he i hi
      rw [he]
      exact h.background _ (hj hw) _ hi
    filter_upwards [he,ho.eventually hP] with w he hP
    rw [he]
    exact hP.on_smaller (by linarith)
  filter_upwards [hc] with w hc
  have he : T.point (C.ordAt ξ) (w,0) = C.pointAt ξ w.2 := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact ((T.D w).scale_ray _ ((T.back d w).le.trans (hs w))).trans (congrArg Complex.ofReal (hc i))
  exact congrArg D.root he

theorem Reading.null_near (hn : D.Null (ξ '' J)) (hy : y ∈ J) :
    ∀ᶠ w in (C.box.free ×ˢ 𝓝 y).bind 𝓝, D.root (C.pointAt ξ w) = 0 := by
  rw [← C.map_site y,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨A,B,T,K,hf,hh,hi,_,hv,hs,_⟩ := h.probe hy m hm 0
  exact le_principal_iff.mpr ((hv.and (hf.null_origin h.tree.legal hi hh hn (Eventually.of_forall hs))).mono
    fun _ he => he.1.symm.trans he.2)

theorem Reading.diagonal (v : Exponent (C.n+1)) (f : Bool → Y → ℂ) (d : ℕ)
    (hf : Tree.Lead (ξ '' J) D v f d) (ha : ∀ σ,AnalyticOnNhd ℂ (f σ) (ξ '' J)) :
    EqOn (f false) (f true) (ξ '' J) := by
  rintro _ ⟨y,hy,rfl⟩
  let l := (C.box.free ×ˢ 𝓝 y).bind 𝓝
  have hu : C.box.free ×ˢ 𝓝 y ≤ l := fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds
  have : l.NeBot := ((C.box.hx.prodMk (tendsto_const_nhds (x := y))).mono_right hu).neBot
  suffices hh : ∀ᶠ _ in l, f false (ξ y) = f true (ξ y) from hh.exists.choose_spec
  rw [show l = _ from (C.map_site y).symm,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨A,B,T,K,hf',_,hi,ht,_,hs,_⟩ := h.probe hy m hm d
  have hl := (hf' T hi).lateral_leaf h.tree.legal hi.subset hi.band ht
    (fun σ => (ha σ _ (mem_image_of_mem _ hy)).continuousAt) hf
  have hr := (hf' T hi).regular
  rw [← (T.match_bands D (ξ '' J) (C.ordAt ξ)).root] at hr
  have he := (hl.limit (hf'.expands h.tree.legal hi) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) (Eventually.of_forall hs)).1.symm
  exact le_principal_iff.mpr (Eventually.of_forall fun _ => he)

theorem Reading.norm_near {e : Exponent (C.n+1)} {f : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) D e f d) (hy : y ∈ J) (ha : ContinuousAt f (ξ y)) :
    Tendsto (fun w => D.root (C.pointAt ξ w) / C.W.monomial e w)
      ((C.box.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 (f (ξ y))) := by
  rw [← C.map_site y,tendsto_map'_iff,Tendsto,map_le_iff_le_comap,le_iff_ultrafilter]
  intro m hm
  rw [← map_le_iff_le_comap]
  obtain ⟨A,B,T,K,hf',_,hi,ht,hv,hs,hc⟩ := h.probe hy m hm d
  let R := T.bands (C.ordAt ξ) (ξ '' J) D
  have hR := (T.match_bands D (ξ '' J) (C.ordAt ξ)).root
  have hl := (hf' T hi).leaf h.tree.legal hi.subset hi.band ht ha hf
  have hr := (hf' T hi).regular
  rw [← hR] at hr hv
  obtain ⟨_,hu⟩ := hl.limit (hf'.expands h.tree.legal hi) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) (Eventually.of_forall hs)
  refine hu.congr' ?_
  filter_upwards [hv,hc] with w hv hc
  change (R w).band [] 0 = _ at hv
  change T.factors (Moving.coefficients e) _ (w,((0:ℝ):ℂ)) * (R w).band [] _ = _
  rw [T.factors_match _ _ ((T.back _ _).le.trans (hs w)) hc,Complex.ofReal_zero,hv]
  exact (div_eq_inv_mul _ _).symm

end Hilbert16.Insertion.System

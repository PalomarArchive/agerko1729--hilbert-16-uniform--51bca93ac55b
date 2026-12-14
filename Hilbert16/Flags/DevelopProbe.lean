module

public import Hilbert16.Flags.ResolvedSolve
public import Hilbert16.Flags.BoundedRecovery

@[expose] public section

/-! The weak collar transitions still give open-neighborhood
identities and normalized limits on arbitrary pinned graphs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Gluing
variable {α : Type*} {β Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)} {ord : β × ℂ → Y}

theorem Moving.Developed.null_origin [NormedSpace ℝ Y] (hd : T.Developed ord D)
    (hf : T.Expands (T.bands ord J D))
    (hi : T.Inputs bg J K ord) (hn : D.Null J)
    (hs : ∀ᶠ x in m, T.stage 0 x ≤ 0) :
    ∀ᶠ x in m, T.eval ord D.root (x,0) = 0 := by
  let R := T.bands ord J D
  have he := (T.match_bands D J ord).root
  have hr := Moving.NearRow.whole hd.fits.1
  have ha : ∀ᶠ x in T.points 0 (T.zone (Fin.last n)), AnalyticAt ℂ (fun z => T.eval ord D.root (x.1,z)) x.2 := by
    have hh := eventually_all.mpr fun j => (T.Z_hol (Fin.le_last j) 0).filter_mono (T.sectors 0 _)
    filter_upwards [hd.hol,hh,(hi.band.higher (Fin.zero_le (Fin.last n))).hol] with x hx hz ho
    exact hx.comp_of_eq ((AnalyticAt.pi hz).prod ho) rfl
  rw [← he] at hr ha ⊢
  filter_upwards [hf,hr.fixed,T.fixed ha,T.every.mp ha,hs] with x he hr ha ha' hs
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

namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α X Y : Type} (C : System α) [TopologicalSpace X] [LocallyCompactSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {ξ : X → Y} {bg : Fin (C.n+1) → Y → ℂ}
  {z : C.box.Y} {y : X} {J : Set X} (hj : J ∈ 𝓝 y) (hc : ContinuousOn ξ J)
include hj hc

variable {D : Tree C.n Y (C.n+1)} (hd : C.M.Development bg (ξ '' J) D)
include hd

theorem pinned_developed_null (hn : D.Null (ξ '' J)) :
    ∀ᶠ w in C.pinned ξ bg z y, D.root (C.sensed ξ w) = 0 := by
  rw [pinned_eq,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨k,hk⟩ := hd.tests
  obtain ⟨A,hf,B,T,K,hi,_,heq,hs,_⟩ := (hk.and (C.pin_probe hj hc m hm k)).exists
  have hs' : ∀ w, (T.delay k).stage 0 w ≤ 0 := by simpa only [T.delay_stage,add_zero] using hs
  apply le_principal_iff.mpr
  filter_upwards [heq,(hf T hi).null_origin (NearAll.expands hf.near hd.legal (hi.delay k)) (hi.delay k) hn (Eventually.of_forall hs')] with w heq ha
  exact (congrArg D.root heq).symm.trans ha

theorem pinned_developed_diagonal {e : Exponent (C.n+1)} {f : Bool → Y → ℂ} {d : ℕ}
    (hf : Tree.Lead (ξ '' J) D e f d) (ha : ∀ σ,ContinuousAt (f σ) (ξ y)) :
    ∀ᶠ _ in C.pinned ξ bg z y, f false (ξ y) = f true (ξ y) := by
  rw [pinned_eq,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨k,hk⟩ := hd.tests
  obtain ⟨A,hf',B,V,K,hi,ht,heq,hs,hc⟩ := (hk.and (C.pin_probe hj hc m hm (k+d))).exists
  let T := V.delay k
  have hs' : ∀ w, T.stage d w ≤ 0 := by simpa only [T,V.delay_stage] using hs
  have hR := (T.match_bands D (ξ '' J) (C.pinOrd ξ)).root
  have hl := (hf' V hi).fits.lateral_leaf hd.legal hi.subset (hi.delay k).band
    (ht.mono_left (V.delay_le _ _ _)) ha hf
  have hr := Moving.NearRow.whole (hf' V hi).fits.1
  rw [← hR] at hr
  obtain ⟨he,_⟩ := hl.limit (NearAll.expands hf'.near hd.legal (hi.delay k)) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) (Eventually.of_forall hs')
  exact le_principal_iff.mpr (Eventually.of_forall fun _ => he.symm)

theorem pinned_developed_first {e : Exponent (C.n+1)} {f : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) D e f d) (ha : ContinuousAt f (ξ y)) :
    Tendsto (fun w => D.root (C.sensed ξ w) / C.W.monomial e w.1)
      (C.pinned ξ bg z y) (𝓝 (f (ξ y))) := by
  rw [pinned_eq,tendsto_map'_iff,Tendsto,map_le_iff_le_comap,le_iff_ultrafilter]
  intro m hm
  rw [← map_le_iff_le_comap]
  obtain ⟨k,hk⟩ := hd.tests
  obtain ⟨A,hf',B,V,K,hi,ht,heq,hs,hc⟩ := (hk.and (C.pin_probe hj hc m hm (k+d))).exists
  let T := V.delay k
  have hs' : ∀ w, T.stage d w ≤ 0 := by simpa only [T,V.delay_stage] using hs
  let R := T.bands (C.pinOrd ξ) (ξ '' J) D
  have hR := (T.match_bands D (ξ '' J) (C.pinOrd ξ)).root
  have hv : ∀ σ, T.Lateral (f ∘ C.pinOrd ξ) σ (f (ξ y)) := by
    intro σ
    filter_upwards [Moving.tiny] with ε hε
    exact (ha.tendsto.comp ht).mono_left ((inf_le_left.trans (T.collar_zone 0 0 hε)).trans (V.delay_le _ _ _))
  have hl := (hf' V hi).fits.leaf hd.legal hi.subset (hi.delay k).band hv hf
  have hr := Moving.NearRow.whole (hf' V hi).fits.1
  rw [← hR] at hr
  obtain ⟨_,hu⟩ := hl.limit (NearAll.expands hf'.near hd.legal (hi.delay k)) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) (Eventually.of_forall hs')
  refine hu.congr' ?_
  filter_upwards [heq,hc] with w heq hc
  have hv : (R w).band [] 0 = D.root (C.sensed ξ (w.1.2,w.2)) :=
    (congrFun hR (w,0)).trans (congrArg D.root heq)
  change T.factors (Moving.coefficients e) _ (w,((0:ℝ):ℂ)) * (R w).band [] _ = _
  rw [T.factors_match _ _ ((T.back _ _).le.trans (hs' w)) hc,Complex.ofReal_zero,hv]
  exact (div_eq_inv_mul _ _).symm

end Hilbert16.Insertion.System

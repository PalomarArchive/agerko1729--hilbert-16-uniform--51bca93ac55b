module

public import Hilbert16.Flags.GraphProbe

@[expose] public section

/-! Leading limits and local identities with linked but independent parameters. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α X Y : Type} (C : System α) [TopologicalSpace X] [LocallyCompactSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ξ : X → Y} {bg : Fin (C.n+1) → Y → ℂ}
  {z : C.box.Y} {y : X} {J : Set X} (hj : J ∈ 𝓝 y) (hc : ContinuousOn ξ J)
include hj hc

theorem pinned_ambient : Tendsto (C.sensed ξ) (C.pinned ξ bg z y) (C.M.ambient bg (ξ y)) := by
  rintro s ⟨K,hK,hA⟩
  let W := J ∩ ξ ⁻¹' K
  have hw : W ∈ 𝓝 y := inter_mem hj ((hc.continuousAt hj).tendsto hK)
  have he : ξ '' W ⊆ K := image_subset_iff.mpr inter_subset_right
  change ∀ᶠ w in C.pinned ξ bg z y, C.sensed ξ w ∈ s
  rw [pinned_eq,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨A,hA,B,T,K,hi,_,heq,hs,_⟩ := (hA.and (C.pin_probe hw (hc.mono inter_subset_left) m hm 0)).exists
  apply le_principal_iff.mpr
  filter_upwards [heq,T.every.mp (hA T (hi.mono he))] with w heq ha
  change C.sensed ξ (w.1.2,w.2) ∈ s
  rw [← heq]
  exact ha 0 ((T.D w).ray_zone _ ((T.back 0 w).le.trans (hs w))) (hs w)

variable {D : Tree C.n Y (C.n+1)} (hd : C.M.Certified bg (ξ '' J) D le_rfl)
include hd

theorem pinned_null (hh : ∀ᶠ A in atTop, C.M.HoloAll A bg (ξ '' J) D.root) (hn : D.Null (ξ '' J)) :
    ∀ᶠ w in C.pinned ξ bg z y, D.root (C.sensed ξ w) = 0 := by
  rw [pinned_eq,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨A,hf,hh,B,T,K,hi,_,heq,hs,_⟩ := (hd.fits.and (hh.and (C.pin_probe hj hc m hm 0))).exists
  apply le_principal_iff.mpr
  filter_upwards [heq,hf.null_origin hd.legal hi hh hn (Eventually.of_forall hs)] with w heq ha
  exact (congrArg D.root heq).symm.trans ha

theorem pinned_diagonal {e : Exponent (C.n+1)} {f : Bool → Y → ℂ} {d : ℕ}
    (hf : Tree.Lead (ξ '' J) D e f d) (ha : ∀ σ,ContinuousAt (f σ) (ξ y)) :
    ∀ᶠ _ in C.pinned ξ bg z y, f false (ξ y) = f true (ξ y) := by
  rw [pinned_eq,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨A,hf',B,T,K,hi,ht,heq,hs,hc⟩ := (hd.fits.and (C.pin_probe hj hc m hm d)).exists
  have hR := (T.match_bands D (ξ '' J) (C.pinOrd ξ)).root
  have hl := (hf' T hi).lateral_leaf hd.legal hi.subset hi.band ht ha hf
  have hr := (hf' T hi).regular
  rw [← hR] at hr
  obtain ⟨he,_⟩ := hl.limit (hf'.expands hd.legal hi) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) (Eventually.of_forall hs)
  exact le_principal_iff.mpr (Eventually.of_forall fun _ => he.symm)

theorem pinned_first {e : Exponent (C.n+1)} {f : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) D e f d) (ha : ContinuousAt f (ξ y)) :
    Tendsto (fun w => D.root (C.sensed ξ w) / C.W.monomial e w.1)
      (C.pinned ξ bg z y) (𝓝 (f (ξ y))) := by
  rw [pinned_eq,tendsto_map'_iff,Tendsto,map_le_iff_le_comap,le_iff_ultrafilter]
  intro m hm
  rw [← map_le_iff_le_comap]
  obtain ⟨A,hf',B,T,K,hi,ht,heq,hs,hc⟩ := (hd.fits.and (C.pin_probe hj hc m hm d)).exists
  let R := T.bands (C.pinOrd ξ) (ξ '' J) D
  have hR := (T.match_bands D (ξ '' J) (C.pinOrd ξ)).root
  have hl := (hf' T hi).leaf hd.legal hi.subset hi.band ht ha hf
  have hr := (hf' T hi).regular
  rw [← hR] at hr
  obtain ⟨_,hu⟩ := hl.limit (hf'.expands hd.legal hi) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) (Eventually.of_forall hs)
  refine hu.congr' ?_
  filter_upwards [heq,hc] with w heq hc
  have hv : (R w).band [] 0 = D.root (C.sensed ξ (w.1.2,w.2)) :=
    (congrFun hR (w,0)).trans (congrArg D.root heq)
  change T.factors (Moving.coefficients e) _ (w,((0:ℝ):ℂ)) * (R w).band [] _ = _
  rw [T.factors_match _ _ ((T.back _ _).le.trans (hs w)) hc,Complex.ofReal_zero,hv]
  exact (div_eq_inv_mul _ _).symm

end Hilbert16.Insertion.System

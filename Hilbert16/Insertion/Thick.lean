module

public import Hilbert16.Insertion.Calibration
public import Hilbert16.Reexpansion.Newton
public import Hilbert16.Elimination.Correction

@[expose] public section

/-! Uniform estimates on ordinary boxes with freely moving anchors. -/

noncomputable section
open Filter Set Function Topology Asymptotics
namespace Hilbert16.Elimination.Box
variable (B : Box)

def translate (p : ℕ × B.X) := B.x p.1 + p.2
def drift := map B.translate (atTop ×ˢ 𝓝 0)

theorem translates {ι : Type*} {l : Filter ι} {σ : ι → ℕ} (hσ : Tendsto σ l atTop) {p : ι → B.X}
    (hp : Tendsto (fun i => p i - B.x (σ i)) l (𝓝 0)) : Tendsto p l B.drift := by
  refine ((tendsto_map (f := B.translate)).comp (hσ.prodMk hp)).congr' ?_
  exact Eventually.of_forall fun _ => add_sub_cancel _ _

abbrev thick : Box := {B with free := B.drift, hx := B.translates tendsto_id (by simp)}

theorem thick_at (y : B.Y) :
    B.drift ×ˢ 𝓝 y = map (Prod.map B.translate id) ((atTop ×ˢ 𝓝 0) ×ˢ 𝓝 y) :=
  prod_map_left _ _ _

theorem drift_map (D : Box) (A : D.X →L[ℝ] B.X) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (he : Tendsto (fun i => A (D.x i) - B.x (σ i)) atTop (𝓝 0)) :
    Tendsto A D.drift B.drift := by
  rw [show D.drift = map _ _ from rfl,tendsto_map'_iff]
  apply B.translates (hσ.comp tendsto_fst)
  have hs : Tendsto (fun p : ℕ × D.X => A p.2) (atTop ×ˢ 𝓝 0) (𝓝 0) :=
    by simpa only [map_zero,comp_def] using (A.continuous.tendsto 0).comp
        (show Tendsto Prod.snd (atTop ×ˢ 𝓝 (0:D.X)) (𝓝 0) from tendsto_snd)
  have h := (he.comp tendsto_fst).add hs
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun p => by dsimp [translate]; rw [map_add]; abel)

variable {B}

theorem Correction.displacement (H : Correction B) :
    Tendsto (fun i => H.q i - B.atHit i) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [← dist_eq_norm,dist_comm] using H.small)

theorem Correction.free_shift (H : Correction B) :
    Tendsto (fun i => H.box.x i - B.x i) atTop (𝓝 0) :=
  (continuous_fst.tendsto 0).comp H.displacement

theorem Correction.thick (H : Correction B) : H.box.drift = B.drift := by
  have ht : Tendsto (fun i => B.x i - H.box.x i) atTop (𝓝 0) := by
    simpa only [neg_sub,neg_zero] using H.free_shift.neg
  have h₁ := B.drift_map H.box (ContinuousLinearMap.id ℝ _) tendsto_id H.free_shift
  have h₂ := H.box.drift_map B (ContinuousLinearMap.id ℝ _) tendsto_id ht
  exact le_antisymm (tendsto_id'.mp h₁) (tendsto_id'.mp h₂)

theorem Correction.ranges_thick (H : Correction B) : H.box.ranges ≤ B.thick.ranges :=
  prod_mono_left _ (B.translates tendsto_id H.free_shift)

end Hilbert16.Elimination.Box

namespace Hilbert16.Insertion.System
open Flags Elimination
variable {α : Type} (D : System α)

theorem thick_ordered (y : Y D.f) : D.Ordered id (D.box.drift ×ˢ 𝓝 y) := by
  let q := Prod.map D.box.translate (@id (Y D.f))
  let U : D.Vicinity q ((atTop ×ˢ 𝓝 0) ×ˢ 𝓝 y) :=
    ⟨_,tendsto_fst.comp tendsto_fst,y,tendsto_snd,by
      simpa only [q,Prod.map_fst,Box.translate,comp_apply,add_sub_cancel_left] using
        (show Tendsto (fun p : (ℕ × X D.f) × Y D.f => p.1.2) ((atTop ×ˢ 𝓝 0) ×ˢ 𝓝 y) (𝓝 0) from
          tendsto_snd.comp tendsto_fst)⟩
  rw [D.box.thick_at]
  exact ⟨fun j => tendsto_map'_iff.mpr (U.ordered.grows j),fun h => isLittleO_map.mpr (U.ordered.less h)⟩

def thickScales : Scales D.box.thick (D.n+1) where
  Z := D.W.Z
  grows y i := (D.thick_ordered y).grows i.rev
  separated y _ _ h := (D.thick_ordered y).less (Fin.rev_lt_rev.mpr h)

end Hilbert16.Insertion.System

module

public import Hilbert16.Reexpansion.Coarse

@[expose] public section

/-!
# The two coarse tolerance steps (§8.77)

The request to the lower call is a fixed integer. It uses
the even power of the normalized mass. The new independent
residual and its derivatives are never inverted.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box

variable {B D : Box} {F : B.Scalar} {A : B.Axis} {L : HitFloor} {m : ℕ}

theorem Squeeze.simple (C : A.Simple F) (h : L.Negligible (F ∘ B.atHit)) : Squeeze B F L := by
  have hh : L.Negligible (fun i => A.field F (A.rest.atHit i,A.z i)) :=
    h.congr (Eventually.of_forall fun _ => congrArg F (Prod.ext rfl (A.read_coords _).symm))
  intro k
  let V : Coarse A L (external A.rest L) := ⟨A.field F,C,Change.same _,k,hh⟩
  exact ⟨V.box,V.change,V.fits_simple rfl⟩

variable (C : A.Contacts F m) (R : (external A.rest L).Change D)
  (hw : L.Negligible (A.w F m)) (k : ℕ)

def spread : Coarse A L D := ⟨vertical (A.field F) (m-1),C.chart,R,k+1,hw⟩

set_option maxHeartbeats 800000 in
theorem spread_fits (h : Fitted R C.H (k*(2*m.factorial)+1)) :
    Fitted (spread C R hw k).change F k := by
  let V := spread C R hw k
  let P := C.along V.param_limit (C.chart.limit.comp V.point_limit)
  have he : P.w =ᶠ[V.box.slices] fun t => (V.point (V.box.slice t)).2 := by
    filter_upwards [V.point_limit.eventually C.chart.large] with t ht
    exact C.chart.apply_restore ht
  have h₁ : V.floor.Within (k+1) P.w := by
    apply Floor.within_of_ratio (u := 0)
    exact V.height_ratio.congr' (he.symm.mono fun t ht => congrArg (· / V.floor.r t ^ V.j) ht)
  have h₂ : V.floor.Within (k*(2*m.factorial)+1) P.H := by
    apply Floor.within_of_ratio (u := 0)
    unfold Fitted at h
    have hh := h.comp V.lower
    refine hh.congr' (Eventually.of_forall fun t => ?_)
    rfl
  have ht := P.coarse (L := V.floor) (J := k+1) (M := k) (lt_add_one k) h₁ h₂
  exact ht

variable {C R hw k}

theorem Squeeze.coarse (hw : L.Negligible (A.w F m)) (hh : Squeeze A.rest C.H L) : Squeeze B F L := by
  intro k
  obtain ⟨D,R,hR⟩ := hh (k*(2*m.factorial)+1)
  exact ⟨_,_,spread_fits C R hw k hR⟩

end Hilbert16.Reexpansion.External

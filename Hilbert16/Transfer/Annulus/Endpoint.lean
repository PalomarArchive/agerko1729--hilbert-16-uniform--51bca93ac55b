module

public import Hilbert16.Transfer.Annulus.Spot

@[expose] public section

/-! A trajectory of the holomorphic annular transfer preserves
the approximate first integral to exponentially small error. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Added
open Transfer.Sector.Annulus (Charge Grid Mesh Basic)
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ} {x : Input (P × Amps m) n}
  {e : Bool} {C κ : ℝ} {v : Site}

def marginH (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input (P × Amps m) n) (k : ℕ) :=
  (2+18*‖L x.2.2‖)*(locus F e x).margin F.budget k κ

lemma via {x y z : ℂ} {a b : ℝ} (h : ‖x-y‖ ≤ a) (k : ‖y-z‖ ≤ b) : ‖x-z‖ ≤ a+b :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h k)

namespace Regular
variable {F : Source U p f} (T : Regular F e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include T

theorem endpoint (h : (H C S E β f R).Safe (x,a)) (k : ℕ) :
    let z := (H C S E β f R).finish (x,a)/(F.D.r:ℂ)
    ‖profile F e κ x true k z-profile F e κ x false k (a/(F.D.r:ℂ))‖ ≤ marginH F e κ x k := by
  obtain ⟨u,v,w,r,hw⟩ := h.runs
  have hA := (T.run _ r.first).endpoint k
  have hB := (T.run _ r.second).endpoint k
  have hC := (T.run _ r.third).endpoint k
  have hu : u 0 = a := r.first.start
  have hv : v 0 = u 1 := r.second.start
  have he : w 0 = v 1 := r.third.start
  obtain ⟨ha,hb,hc,hd⟩ := T.track.itinerary true
  simp only [H] at hA hB hC
  rw [ha,hb,hu] at hA
  rw [hc,hv] at hB
  rw [he,hd,hw] at hC
  have hz := T.scaled h.bound.le
  have ha' := T.scaled (hu ▸ r.first.room ⟨0,le_rfl,zero_le_one⟩)
  have hx := (T.point_home true hz).terminal true k (atEnd F T.track true)
  have hy := (T.point_home false ha').terminal false k (atEnd F T.track false)
  rw [norm_sub_rev] at hx
  dsimp only
  rw [T.profile_eq true k hz,T.profile_eq false k ha']
  exact (via hx (via hC (via hB (via hA hy)))).trans_eq (by unfold marginH; ring)

end Regular
end Hilbert16.Interior.Contour.Added

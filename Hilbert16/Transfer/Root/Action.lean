module

public import Hilbert16.Transfer.Root.Trace
public import Hilbert16.Transfer.Root.Extent

@[expose] public section

/-! The endpoint equation for a complete additive root transfer. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {C d κ : ℝ} {v : Site} (h : Admissible e C v)

open Transfer.Sector.Root
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {n : ℕ} {E : Profile n}
  {up : Bool} {U : Mesh (Fin n)} {f : Phase P (Amps n) → ℂ} {R : ℝ} {x : Input P n}

def spot (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input P n) (out : Bool) (z : ℂ) :=
  F.scene.pick .value out e κ (background x) (q x.2.2) (Q x.2.2) (home x.2.2 out) z

def bias (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input P n) (out : Bool) :=
  F.scene.drift out e κ (background x) (q x.2.2) (Q x.2.2) (home x.2.2 out)

def marginG (s κ B : ℝ) := Real.exp (2*(Transfer.Sector.Root.Site.extra s*(21+Real.log B)*(3200*Law.tax))) *
  (120*B)*(4*(3200*Law.tax)^2*Real.exp (1-κ))

namespace Regular
variable {F : Source U p f} (H : Regular F E up e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include H

lemma point_home (out : Bool) (hz : ‖z‖ ≤ 1) :
    (locus F e x).Point F.budget κ 4 (home x.2.2 out) z := by
  have hr := H.track.home_range (d:=1) out (by simpa using H.far)
  exact ⟨H.paid,⟨by norm_num,hr.1,H.track.end_node.q_ne,H.track.total_pos,hr.2.1,hr.2.2⟩,H.first,H.last,hz⟩

lemma args (out : Bool) (hz : ‖z‖ < 2) :
    Scene.args out U.s (background x) (q x.2.2) (Q x.2.2) (home x.2.2 out) z ∈ box F.J := by
  obtain ⟨ha,hb,hc⟩ := H.track.ratios U.pos.le U.small
  cases out
  · exact ⟨H.param,ha,by norm_num [Scene.args],by norm_num [Scene.args],hz⟩
  exact ⟨H.param,ha,hb,hc,hz⟩

lemma value (out : Bool) (hz : ‖z‖ ≤ 1) :
    spot F e κ x out z = (locus F e x).U κ (home x.2.2 out) z :=
  F.scene.pick_value (fun h => by simp [home,h]) (H.point_home out hz).toRange.side (H.args out (by linarith))

lemma drift (out : Bool) : bias F e κ x out = (locus F e x).S κ (home x.2.2 out) := by
  have hz : ‖(0:ℂ)‖ ≤ 1 := by simp
  exact F.scene.drift_eq (fun h => by simp [home,h]) (H.point_home out hz).toRange.side
    (H.point_home false hz).toRange.side (H.args out (by simp)) (H.args false (by simp))

lemma deviation (out : Bool) (hz : ‖z‖ ≤ 1) : ‖spot F e κ x out z-z‖ ≤ 1/100 := by
  rw [H.value out hz,← share_size]
  exact (H.point_home out hz).deviation

lemma log (hu : (locus F e x).Range 4 z) : ‖(locus F e x).log z‖ ≤ extent x.2.2 :=
  H.track.log_bound H.far hu.left hu.right

theorem endpoint (h : (G C E up f R).Safe (x,a)) :
    let z := (G C E up f R).finish (x,a)/(F.D.r:ℂ)
    ‖spot F e κ x up z - Complex.exp (-L x.2.2) * Complex.exp (bias F e κ x up-bias F e κ x (!up)) *
      spot F e κ x (!up) (a/(F.D.r:ℂ))‖ ≤ marginG U.s κ ‖Q x.2.2‖ := by
  let A := locus F e x
  let t := x.2.2
  let V := (G C E up f R)
  let z := V.finish (x,a)/(F.D.r:ℂ)
  let K := A.cost κ (40*‖Q t‖) (extent t)
  obtain ⟨u,v,w,r,hw⟩ := h.runs
  have h₁ := H.run _ r.first
  have h₂ := H.run _ r.second
  have h₃ := H.run _ r.third
  have hA := h₁.endpoint (fun _ ht => H.log (h₁.atTime _ ht).toRange)
  have hB := h₂.endpoint (fun _ ht => H.log (h₂.atTime _ ht).toRange)
  have hC := h₃.endpoint (fun _ ht => H.log (h₃.atTime _ ht).toRange)
  have hu : u 0 = a := r.first.start
  have hv : v 0 = u 1 := r.second.start
  have he : w 0 = v 1 := r.third.start
  obtain ⟨ha,hb,hc,hd⟩ := H.track.itinerary up
  simp only [G] at hA hB hC
  rw [ha,hb,hu,first_speed] at hA
  rw [hc,hv] at hB
  rw [he,hd,hw,first_speed] at hC
  have hs := Transfer.Sector.Root.Site.append H.track.reach.le (Transfer.Sector.Root.Site.append H.track.central.le hA hB) hC
  rw [show pivot C _ + strip C _ + pivot C _ = L t by unfold strip t; ring] at hs
  have hz := H.scaled h.bound.le
  have ha' := H.scaled (hu ▸ r.first.room ⟨0,le_rfl,zero_le_one⟩)
  have hp := H.point_home up hz
  dsimp only
  rw [H.value up hz,H.value (!up) ha',H.drift,H.drift]
  refine (hp.actual (H.log hp.toRange) hs).trans_eq ?_
  change Real.exp (A.size (extent t))*(K+K+K)=marginG U.s κ ‖Q t‖
  have hi : A.size (extent t) = Transfer.Sector.Root.Site.extra U.s*(21+Real.log ‖Q t‖)*(3200*Law.tax) := by
    unfold Transfer.Sector.Root.Site.size extent
    change Transfer.Sector.Root.Site.extra U.s * _ * _ = _
    ring
  unfold K Transfer.Sector.Root.Site.cost marginG
  rw [← hi,two_mul,Real.exp_add]
  ring

end Regular
end Hilbert16.Interior.Contour

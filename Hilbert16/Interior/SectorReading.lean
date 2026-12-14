module

public import Hilbert16.Interior.SectorSlotBand

@[expose] public section

/-! # Both endpoint rows in a single list of independent analytic arguments -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : L.View bg J r} {D : Pivots L r} {s : ℝ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Gauge
open Interior Function Metric
variable {P} (G : Gauge D V) {a : Filter (Point n Y)} {b C : ℝ}

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J' : Set Z}
    (H : Row J' b s) {B' : Y × (Slot → ℂ) → Z}

def project (i : Slot) (w : Y × (Slot → ℂ)) := w.2 i

lemma project_hol (i : Slot) (w : Y × (Slot → ℂ)) : AnalyticAt ℂ (project i) w :=
  analyticAt_pi_iff.mp analyticAt_snd i

def carrier (D : Pivots L r) (J : Set Y) (out : Bool) : Carrier (J ×ˢ (cube D).closed) where
  val := project (if out then .upper else .lower)
  rate := if out then D.v else D.u
  pos := by cases out; exact D.small; exact D.large
  analytic w _ := project_hol _ w
  near w hw := by
    have he (i) := mem_closedBall.mp (hw.2 i)
    simp only [dist_eq_norm] at he
    cases out
    · exact he .lower
    exact he .upper

def κ (D : Pivots L r) (w : Point n Y) := D.v*‖w.1 r‖
def optional (y : Y) : Option ℂ := if D.t=0 then some (G.centre y) else none

def read (B' : Y × (Slot → ℂ) → Z) (out e : Bool) (u : ℝ) (w : Point n Y) :=
  let y := B' (w.2,G.values s w)
  if out then Relative.approx (1/(16*H.A)*κ D w) H.column ((G.position w)⁻¹,1,y)
  else H.read (D.tag e w) (κ D w-u) (G.q w) (G.slow s w) y

def origin (B' : Y × (Slot → ℂ) → Z) (out e : Bool) (y : Y) :=
  let z := B' (y,G.centres s y)
  if out then H.column 0 (1,z) else if D.t=0 then H.fn e 0 (G.centre y,z) else H.jet 0 0 z

variable [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot]
    (ht : D.t=0 → 4*max 1 b < D.u) (hs : 0 < s) (hs' : s ≤ 1) (ho : IsOpen J')
    (hb : D.Book P s) (ha : AnalyticOnNhd ℂ B' (J ×ˢ (cube D).closed))
    (hm : MapsTo B' (J ×ˢ (cube D).closed) J')
include ht hs hs' ho hb ha hm
set_option maxHeartbeats 800000 in
theorem reading [CompleteSpace Z] (out e : Bool) {u : ℝ} (hu : 0 ≤ u) :
    P.Track G.air (G.read H B' out e u) r.isLt.le (G.origin H B' out e) := by
  have hf : D.t=0 → 2 < D.u := fun h => by linarith [ht h,le_max_left 1 b]
  let F := G.fill hf hs hs' hb
  cases out
  · let R := carrier D J false
    have hx : ∀ x∈J ×ˢ (cube D).closed, ‖project .unit x‖ ≤ 2 := fun _ hw => mem_closedBall_zero_iff.mp (hw.2 .unit)
    have hv := F.inner H D R ho ha hm (fun _ _ => V.analytic _) hb e rfl ht hs hs' hu
      (fun w _ => project_hol .unit w) hx (G.flight.entry e ht)
    refine hv.congr ?_
    filter_upwards [G.flight.weight s,G.flight.plane] with w hw hp
    change H.read _ _ (G.inner w*D.clock w) (D.ratio bg s w*G.unit s w) _ = _
    rw [inner,div_mul_cancel₀ _ hp.lo_ne,← hw]
    rfl
  let R := carrier D J true
  let δ := 1/(16*H.A)*D.v
  have hA := zero_lt_one.trans_le H.large
  have hp : 0 < δ := mul_pos (by positivity) D.large
  have hd : R.base H.A*δ ≤ 1/4 := by
    change H.A/(D.v/2)*(1/(16*H.A)*D.v) ≤ 1/4
    field_simp [D.large.ne',hA.ne']; norm_num
  have hv := F.outer H D R ho ha hm (fun _ _ => V.analytic _) hb hp hd
  refine hv.congr ?_
  filter_upwards [G.flight.plane] with w hw
  change Relative.approx (δ*‖w.1 r‖) H.column ((G.exit w*w.1 r)⁻¹,1,_) = _
  rw [exit,div_mul_cancel₀ _ hw.hi_ne,show δ*‖w.1 r‖ = _ from mul_assoc _ _ _]
  rfl

end Gauge
end Canvas
end Hilbert16.Flags.Layout

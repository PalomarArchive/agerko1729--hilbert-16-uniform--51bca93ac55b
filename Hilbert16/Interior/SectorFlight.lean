module

public import Hilbert16.Interior.SectorGauge
public import Hilbert16.Interior.SectorFill

@[expose] public section

/-! # An upper band of separated additive clocks -/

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

structure Plane (w : Point n Y) : Prop where
  ord : w.2 ∈ J
  right : 0 < (w.1 r).re
  left : 0 < (D.clock w).re
  signR : 0 ≤ Contour.im (Tree.sign w) (w.1 r)
  signL : 0 ≤ Contour.im (Tree.sign w) (D.clock w)
  high : 0 < (G.len w).re
  low : 0 < (G.q w).re
  eq : D.height bg w = Contour.diff ((D.u:ℂ)*D.clock w) ((D.v:ℂ)*w.1 r)

structure Flight (a : Filter (Point n Y)) : Prop where
  plane : ∀ᶠ w in a,G.Plane w
  lower : D.t ≠ 0 → Tendsto G.inner a (𝓝 (D.u:ℂ))
  upper : Tendsto (fun w => G.len w/w.1 r) a (𝓝 (D.v:ℂ))
  vanish : Tendsto (fun w => G.q w/w.1 r) a (𝓝 0)
  size : D.t ≠ 0 → Tendsto (fun w : Point n Y => ‖D.clock w‖) a atTop
  domain : One.Domain a G.len

def air := ⨆ a : {a : Filter (Point n Y) // G.Flight a},a.val
theorem flight : G.Flight G.air where
  plane := eventually_iSup.mpr fun a => a.2.plane
  lower h := tendsto_iSup.mpr fun a => a.2.lower h
  upper := tendsto_iSup.mpr fun a => a.2.upper
  vanish := tendsto_iSup.mpr fun a => a.2.vanish
  size h := tendsto_iSup.mpr fun a => a.2.size h
  domain := ⟨tendsto_iSup.mpr fun a => a.2.domain.large,tendsto_iSup.mpr fun a => a.2.domain.cone⟩

variable {G} {w : Point n Y}
theorem Flight.le (h : G.Flight a) : a ≤ G.air := le_iSup (fun a : {a // G.Flight a} => a.val) ⟨a,h⟩
lemma right_ne {z : ℂ} (h : 0 < z.re) : z ≠ 0 := fun he => by simp [he] at h

namespace Plane
variable (h : G.Plane w)
include h
lemma hi_ne : w.1 r ≠ 0 := right_ne h.right
lemma lo_ne : D.clock w ≠ 0 := right_ne h.left
lemma q_ne : G.q w ≠ 0 := right_ne h.low
lemma big : 0 < (G.Q w).re := add_pos h.low h.high
lemma Q_ne : G.Q w ≠ 0 := right_ne h.big

end Plane

namespace Flight
variable (h : G.Flight a)
include h
theorem outer : Tendsto G.outer a (𝓝 (D.v:ℂ)) := by
  have he := h.vanish.add h.upper
  rw [zero_add] at he
  exact he.congr' (.of_forall fun w => (add_div _ _ _).symm)

theorem ratio : Tendsto (fun w => G.q w/G.len w) a (𝓝 0) := by
  have he := h.vanish.div h.upper (Complex.ofReal_ne_zero.mpr D.large.ne')
  rw [zero_div] at he
  exact he.congr' (h.plane.mono fun w hw => div_div_div_cancel_right₀ hw.hi_ne _ _)

theorem small : Tendsto (fun w => G.q w/G.Q w) a (𝓝 0) := by
  have he := h.vanish.div h.outer (Complex.ofReal_ne_zero.mpr D.large.ne')
  rw [zero_div] at he
  exact he.congr' (h.plane.mono fun w hw => div_div_div_cancel_right₀ hw.hi_ne _ _)

theorem near : ∀ᶠ w in a, ‖G.inner w-(D.u:ℂ)‖ < D.u/2000 := by
  by_cases he : D.t=0
  · filter_upwards [h.plane] with w hw
    simpa only [inner,q,Pivots.clock,he,↓reduceIte,div_one] using G.near he _ hw.ord
  exact ((h.lower he).eventually (ball_mem_nhds _ (div_pos D.small (by norm_num : (0:ℝ)<2000)))).mono
    fun w hw => by rwa [dist_eq_norm] at hw

theorem entry (e : Bool) (ht : D.t=0 → 4*max 1 b < D.u) : ∀ᶠ w in a,D.entry e b w := by
  by_cases he : D.t=0
  · exact .of_forall fun w => by
      cases e <;> simp [Pivots.entry,Pivots.tag,Pivots.clock,he,Contour.im,ht he]
  filter_upwards [h.plane,((h.size he).const_mul_atTop D.small).eventually_gt_atTop (4*max 1 b)] with w hw hh
  exact ⟨hw.left.le,by simpa only [Pivots.tag,he,↓reduceIte] using hw.signL,hh⟩

end Flight
end Gauge
end Canvas
end Hilbert16.Flags.Layout

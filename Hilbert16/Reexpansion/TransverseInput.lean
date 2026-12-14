module

public import Hilbert16.Reexpansion.External

@[expose] public section

/-!
# Coarse rescaling with independent width (§8.77)

At each hit the new ordinary residual is the exact ratio
of the old transverse value to the chosen power of the
external coordinate. Its limit is zero.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box

variable {B D : Box} {A : B.Axis} {L : HitFloor}

structure Coarse (A : B.Axis) (L : HitFloor) (D : Box) where
  K : (B.X × A.E) × ℝ → ℝ
  C : Coordinate A.rest.ranges K A.t
  R : (external A.rest L).Change D
  j : ℕ
  small : L.Negligible (fun i => K (A.rest.atHit i,A.z i))

namespace Coarse
variable (V : Coarse A L D)

def w (i) := V.K (A.rest.atHit i,A.z i)
def residual (i) := V.w (V.R.σ i) / L.r (V.R.σ i)^V.j

theorem lim : Tendsto V.residual atTop (𝓝 0) :=
  (V.small.div (L.visible_r.pow V.j)).zero.comp V.R.inc.tendsto_atTop

abbrev box : Box where
  X := D.X
  Y := D.Y × ℝ
  free := D.free
  x := D.x
  y := fun i => (D.y i,V.residual i)
  b := (D.b,0)
  hx := D.hx
  hy := D.hy.prodMk_nhds V.lim

abbrev floor := sliced V.box (L.pull V.R.inc.tendsto_atTop)

def param (u : V.box.X × V.box.Y) := (u.1,u.2.1)
def datum := V.R.map ∘ V.param
def scale := width A.rest ∘ V.datum
def point (u : V.box.X × V.box.Y) := (input A.rest (V.datum u),V.scale u ^ V.j * u.2.2)
def map (u : V.box.X × V.box.Y) := pair B (A.put (V.C.restore (V.point u))) (V.scale u)

theorem lower : Tendsto (fun t : ℕ × V.box.Y => (t.1,t.2.1)) V.box.slices D.slices :=
  tendsto_fst.prodMk ((continuous_fst.tendsto _).comp tendsto_snd)

theorem scale_eq : scale V ∘ V.box.slice =ᶠ[V.box.slices] V.floor.r :=
  V.lower.eventually (size V.R)

theorem param_limit : Tendsto (fun t => (V.point (V.box.slice t)).1) V.box.slices A.rest.ranges :=
  (large V.R).comp V.lower

theorem u_limit : Tendsto (fun t : ℕ × V.box.Y => t.2.2) V.box.slices (𝓝 0) :=
  (continuous_snd.tendsto V.box.b).comp tendsto_snd

theorem transverse : Tendsto (fun t => (V.point (V.box.slice t)).2) V.box.slices (𝓝 0) := by
  have h := ((V.floor.zero.congr' V.scale_eq.symm).pow V.j).mul V.u_limit
  rw [mul_zero] at h
  exact h

theorem point_limit : Tendsto (V.point ∘ V.box.slice) V.box.slices (A.rest.ranges ×ˢ 𝓝 0) :=
  V.param_limit.prodMk V.transverse

theorem height_ratio : Tendsto (fun t => (V.point (V.box.slice t)).2 / V.floor.r t ^ V.j)
    V.box.slices (𝓝 0) := by
  refine V.u_limit.congr' ?_
  filter_upwards [V.scale_eq,V.floor.pos] with t he hp
  change _ = (V.scale (V.box.slice t)^V.j * t.2.2) / V.floor.r t ^ V.j
  rw [show V.scale (V.box.slice t) = _ from he,mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')]

theorem hits : ∀ᶠ i in atTop, V.point (V.box.atHit i) = (A.rest.atHit (V.R.σ i),V.w (V.R.σ i)) ∧
    V.scale (V.box.atHit i) = L.r (V.R.σ i) := by
  filter_upwards [V.R.hit,V.R.inc.tendsto_atTop.eventually L.pos] with i he hp
  have hs : V.scale (V.box.atHit i) = L.r (V.R.σ i) := congrArg (width A.rest) he
  refine ⟨Prod.ext (congrArg (input A.rest) he) ?_,hs⟩
  change V.scale (V.box.atHit i)^V.j * V.residual i = _
  rw [hs,residual,mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]

theorem anchor : ∀ᶠ i in atTop, V.point (V.box.atHit i) ∈ V.C.U ∧
    V.map (V.box.atHit i) = (external B L).atHit (V.R.σ i) := by
  have ha := V.C.anchor A.rest.hits A.z_limit V.small.zero
  filter_upwards [V.hits,V.R.inc.tendsto_atTop.eventually ha] with i hi ha
  rw [hi.1]
  refine ⟨ha.1,?_⟩
  rw [map,hi.1,hi.2,w,ha.2]
  exact Prod.ext rfl (A.read_coords _)

end Coarse
end Hilbert16.Reexpansion.External

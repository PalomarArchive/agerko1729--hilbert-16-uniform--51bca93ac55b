module

public import Hilbert16.Interior.SceneActionMotion

@[expose] public section

/-! # A full large-action terminal at a simple limiting root -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n d : ℕ}
    {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
    {U : Generic (RegularField d)} {a : RegularField d → Space Q n} {B : RegularField d → ℝ}
    {t z : Reading d} {b : Bool}

theorem LocalFrame.large (H : LocalFrame U t z b) (M : Box Q n) (q : RegularField d → Box.Params Q n) (up : Bool)
    (hr : Bridge.listed M.layers) (ha : AnalyticAt ℝ M.f (p,0,0))
    (hl : Tendsto (argument M q t z) U.tested (𝓝 (p,0,0)))
    (hv : Tendsto (fun x => (q x.1).2.2/Additive.action up (t x)) U.tested (𝓝 0))
    (hw : ∀ L : ℝ, 0 < L → ∀ᶠ x in U.tested, L < Additive.action up (t x))
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      Additive.velocity up M (q x.1) (t x) (z x)*speed t x (x.1.V x.2)) : covered U := by
  intro T hT
  obtain ⟨O,K,ρ,A,ho,hO,hC⟩ := hT.large (pack Q) M up hr ha
  let δ := min (Additive.cap M.layers A.amplitude) A.G.cap
  have hd : 0 < δ := lt_min (div_pos A.positive (Real.exp_pos _)) A.G.pos
  have hi := hl.eventually (near_input ho hd)
  have hv := hv.abs.eventually_lt_const (show |(0:ℝ)| < A.width by simpa using A.pos)
  have hw := (hw (A.low+1) (by linarith [A.nonneg])).mono fun _ h => (lt_add_one _).trans h
  refine H.cover q ((he.and hi).and (hv.and hw)) fun P D g hD =>
    ⟨.large (pack Q) n M O K ρ ρ A D up g,Bridge.large g A up hD hO hC,?_⟩
  intro a p S hq hR hF hh x y hr
  have he : Additive.Relation M D up g p (oriented b a.V) S := by
    intro u hu
    rw [hF.time u hu,hF.state u hu,hq,Frame.speed,hF.dt u hu,hF.dz u hu]
    exact orient_speed (hh u hu).1.1 b
  have hi (u) (hu : u ∈ S) :
      (g p).1 ∈ O.U ∧ ‖M.X (g p) (D.time p u)‖ < Additive.cap M.layers A.amplitude ∧ |D.state p u| < A.G.cap := by
    rw [hq,hF.time u hu,hF.state u hu]
    exact ⟨(hh u hu).1.2.1, (hh u hu).1.2.2.1.trans_le (min_le_left ..), (hh u hu).1.2.2.2.trans_le (min_le_right ..)⟩
  have hv (u) (hu : u ∈ S) : |Additive.detuning D up g (p,u)| < A.width := by
    change |(g p).2.2/Additive.action up (D.time p u)| < _
    rw [hq,hF.time u hu]
    exact (hh _ hu).2.1
  have hw (u) (hu : u ∈ S) : A.low < Additive.action up (D.time p u) := by
    rw [hF.time u hu]
    exact (hh _ hu).2.2
  have hx := hi _ hr.start
  have hy := hi _ hr.stop
  refine ⟨hR,hv,he,fun u hu => (hi u hu).2.2.le.trans A.G.small,hx.1,hx.2.1,hy.2.1,hx.2.2,?_⟩
  unfold Additive.q peak
  split
  · exact hw _ hr.start
  exact hw _ hr.stop

namespace ActionRoot

theorem cover (D : Root.Normal r l f p y) (A : Action.Data D.clock U a B t) (hr : ∀ i, r i ≠ 0)
    (H : LocalFrame U t z b) (hs : Tendsto z U.tested (𝓝 y)) (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x)
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      Action.gain l B t x*f (Damping.arg r a t x,z x)*speed t x (x.1.V x.2)) : covered U := by
  obtain ⟨i,F⟩ := frame D A H hs ht
  refine F.large (model D A hr) (param D A) (!A.e) (profile_grid _ (weight_ne D A hr)) (analytic_force D) (limit D A hr hs) ?_ ?_ (motion D A hr hs ht he)
  · refine A.limit.congr' ?_
    filter_upwards [A.positive] with x hx
    rw [action D A hx]
    rfl
  intro L hL
  filter_upwards [A.positive,A.high L hL] with x hx hh
  rw [action D A hx]
  exact hh

end ActionRoot
end Hilbert16.Interior.Scene

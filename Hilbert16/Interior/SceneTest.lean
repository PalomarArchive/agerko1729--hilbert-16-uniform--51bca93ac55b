module

public import Hilbert16.Interior.SceneCover
public import Hilbert16.Interior.SceneLayers

@[expose] public section

/-! # Sufficient local conditions for genuine box and root labels -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {d n : ℕ}
  {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ} {b : Bool}

def argument (B : Box Q n) (q : RegularField d → Box.Params Q n) (t z : Point (RegularField d) → ℝ)
    (x : Point (RegularField d)) : KernelArg Q n := ((q x.1).1,B.X (q x.1) (t x),z x)

omit [FiniteDimensional ℝ Q] in
theorem near_input {p : Q} {O : Domain Q} (ho : p ∈ O.U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w : KernelArg Q n in 𝓝 (p,0,0), w.1 ∈ O.U ∧ ‖w.2.1‖ < δ ∧ |w.2.2| < δ := by
  have ha : ContinuousAt (fun w : KernelArg Q n => ‖w.2.1‖) (p,0,0) := by fun_prop
  have hb : ContinuousAt (fun w : KernelArg Q n => |w.2.2|) (p,0,0) := by fun_prop
  exact (continuousAt_fst.tendsto.eventually (O.isOpen.mem_nhds ho)).and
    ((ha.tendsto.eventually_lt_const (by simpa using hδ)).and
    (hb.tendsto.eventually_lt_const (by simpa using hδ)))

theorem local_margin {X : Type} [TopologicalSpace X] {f : X → ℝ} {p : X}
    (h : ContinuousAt f p) (hn : f p ≠ 0) :
    ∃ m σ : ℝ, 0 < m ∧ |σ| = 1 ∧ ∀ᶠ x in 𝓝 p, m ≤ σ*f x := by
  rcases lt_or_gt_of_ne hn with h₀|h₀
  · refine ⟨-f p/2,-1,by linarith,by norm_num,?_⟩
    filter_upwards [h.tendsto.eventually_lt_const (show f p < f p/2 by linarith)] with x hx
    linarith
  refine ⟨f p/2,1,by linarith,by norm_num,?_⟩
  filter_upwards [h.tendsto.eventually_const_lt (half_lt_self h₀)] with x hx
  linarith

theorem LocalFrame.box (H : LocalFrame U t z b) (B : Box Q n) (q : RegularField d → Box.Params Q n) {p : Q}
    (hr : Bridge.ordinary B) (ha : AnalyticAt ℝ B.f (p,0,0)) (hn : B.f (p,0,0) ≠ 0)
    (hl : Tendsto (argument B q t z) U.tested (𝓝 (p,0,0)))
    (hp : ∀ᶠ x in U.tested, 0 ≤ (q x.1).2.2)
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      B.gain (q x.1) (t x)*B.f (argument B q t z x)*speed t x (x.1.V x.2)) : covered U := by
  intro M hM
  obtain ⟨O,K,ρ,A,ho,hO,hC⟩ := hM.box (pack Q) B hr ha
  obtain ⟨m,σ,hm,hs,hL⟩ := local_margin ha.continuousAt hn
  let δ := min A.cap (m*Real.exp (-B.r)*A.cap/2)
  have hd : 0 < δ := lt_min A.pos (half_pos (mul_pos (mul_pos hm (Real.exp_pos _)) A.pos))
  have hh := hl.eventually ((near_input ho hd).and hL)
  refine H.cover q (he.and (hp.and hh)) fun P D g hD =>
    ⟨.box (pack Q) n B O K ρ ρ A D g,Bridge.box g A hD hO hC,?_⟩
  intro a p S hq hR hF hh x y hr
  let V := oriented b a.V
  have hid (u) (hu : u ∈ S) :
      ((g p).1,B.X (g p) (D.time p u),D.state p u) = argument B q t z (a,u) := by
    rw [hF.time _ hu,hF.state _ hu,hq]; rfl
  have hv : B.Relation D g p V S := by
    intro u hu
    rw [hid u hu,hF.time u hu,hq,Frame.speed,hF.dt u hu,hF.dz u hu]
    exact orient_speed (hh u hu).1 b
  have hi (u) (hu : u ∈ S) :
      (g p).1 ∈ O.U ∧ ‖B.X (g p) (D.time p u)‖ < δ ∧ |D.state p u| < δ := by
    rw [hq,hF.time u hu,hF.state u hu]
    exact (hh u hu).2.2.1
  have hδ : δ ≤ A.cap := min_le_left ..
  have hx := hi _ hr.start
  have hy := hi _ hr.stop
  have hb : 0 ≤ (g p).2.2 := by rw [hq]; exact (hh _ hr.start).2.1
  have hu : B.Unit D g p S m σ := by
    intro u hu
    rw [hid u hu]
    exact (hh u hu).2.2.2
  have hxy : |D.state p y-D.state p x| < m*Real.exp (-B.r)*A.cap :=
    (abs_sub _ _).trans_lt (by have hh : δ ≤ m*Real.exp (-B.r)*A.cap/2 := min_le_right ..; linarith [hx.2.2,hy.2.2])
  exact ⟨hR,hv,fun u hu => ((hi u hu).2.2.le.trans hδ).trans A.small,hx.1,hb,hx.2.1.trans_le hδ,
    hy.2.1.trans_le hδ,hx.2.2.trans_le hδ,m,σ,hs,hm,hu,hxy⟩

theorem LocalFrame.root (H : LocalFrame U t z b) (B : Damped Q n) (q : RegularField d → Box.Params Q n) {p : Q}
    (hr : Bridge.ordinary B.toBox) (ha : AnalyticAt ℝ B.f (p,0,0)) (hu : AnalyticAt ℝ B.unit (p,0)) (hv : 0 < B.unit (p,0))
    (hl : Tendsto (argument B.toBox q t z) U.tested (𝓝 (p,0,0)))
    (hp : ∀ᶠ x in U.tested, 0 < (q x.1).2.2)
    (hb : B.weighted = false)
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      B.velocity (q x.1) (t x) (z x)*speed t x (x.1.V x.2)) : covered U := by
  intro M hM
  let J : Domain Plane := Domain.whole
  obtain ⟨O,K,ρ,A,ho,hO,hC⟩ := hM.root (pack Q) B hb hr ha hu hv
  have hh := hl.eventually (near_input ho A.pos)
  refine H.cover q (he.and (hp.and hh)) fun P D g hD =>
    ⟨.root (pack Q) n B O K ρ ρ A J D g,Bridge.root g A hD hO Bridge.Margins.whole hC,?_⟩
  intro a p S hq hR hF hh x y hr
  let V := oriented b a.V
  have hv : B.Relation D g p V S := by
    intro u hu
    rw [hF.time u hu,hF.state u hu,hq,Frame.speed,hF.dt u hu,hF.dz u hu]
    exact orient_speed (hh u hu).1 b
  have hi (u) (hu : u ∈ S) :
      (g p).1 ∈ O.U ∧ ‖B.toBox.X (g p) (D.time p u)‖ < A.cap ∧ |D.state p u| < A.cap := by
    rw [hq,hF.time u hu,hF.state u hu]
    exact (hh u hu).2.2
  have hx := hi _ hr.start
  have hy := hi _ hr.stop
  have hb : 0 < (g p).2.2 := by rw [hq]; exact (hh _ hr.start).2.1
  exact ⟨hR,hv,fun u hu => (hi u hu).2.2.le.trans A.small,hx.1,hb,hx.2.1,hy.2.1,hx.2.2,mem_univ _⟩

end Hilbert16.Interior.Scene

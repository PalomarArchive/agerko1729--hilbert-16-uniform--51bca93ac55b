module

public import Hilbert16.Interior.SceneGain

@[expose] public section

/-!
# Limited gains with a nonzero time exponent

The integrated absolute gain equals the absolute change of gain
divided by the exponent magnitude. Consequently a small range of
gain values suffices even when the limiting kernel vanishes.
-/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {d n : ℕ}
  {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ} {b : Bool}

theorem LocalFrame.limited (H : LocalFrame U t z b) (B : Box Q n) (q : RegularField d → Box.Params Q n) {p : Q}
    (hr : Bridge.ordinary B) (ha : AnalyticAt ℝ B.f (p,0,0)) (hn : 0 < B.r)
    (hl : Tendsto (argument B q t z) U.tested (𝓝 (p,0,0))) {L : ℝ}
    (hp : Tendsto (fun x => B.gain (q x.1) (t x)) U.tested (𝓝 L))
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      B.gain (q x.1) (t x)*B.f (argument B q t z x)*speed t x (x.1.V x.2)) : covered U := by
  intro M hM
  obtain ⟨O,K,ρ,A,ho,hO,hC⟩ := hM.box (pack Q) B hr ha
  let δ := Real.exp (-B.r)*A.cap*B.r/2
  have hd : 0 < δ := half_pos (mul_pos (mul_pos (Real.exp_pos _) A.pos) hn)
  have hg := (hp.sub_const L).abs.eventually_lt_const (show |L-L| < δ by simpa using hd)
  have hh := hl.eventually (near_input ho A.pos)
  refine H.cover q (he.and (hg.and hh)) fun P D g hD => ?_
  let J : Box.Label P.X Q n := ⟨B,O,K,ρ,ρ,A,D.ignore,fun s => g s.1,fun _ _ => (g.analyticAt _).comp analyticAt_fst⟩
  refine ⟨.small (pack Q) n J,Bridge.small J hD.ignore (Bridge.Code.first.apply g) hO hC,?_⟩
  intro a p S hq hR hF hh x y hr
  let V := oriented b a.V
  have hv : J.Relation p V S := by
    refine fun w _ => ⟨hR.ignore w,fun u hu _ => ?_⟩
    change fderiv ℝ (D.state p) u (V u) = B.gain (g p) (D.time p u) *
      B.f ((g p).1,B.X (g p) (D.time p u),D.state p u)*D.speed p V u
    rw [hF.time _ hu,hF.state _ hu,hq,Frame.speed,hF.dt u hu,hF.dz u hu]
    exact orient_speed (hh u hu).1 b
  have hi (u) (hu : u ∈ S) :
      |B.gain (g p) (D.time p u)-L| < δ ∧
      (g p).1 ∈ O.U ∧ ‖B.X (g p) (D.time p u)‖ < A.cap ∧ |D.state p u| < A.cap := by
    rw [hq,hF.time u hu,hF.state u hu]
    exact (hh u hu).2
  have hx := hi _ hr.start
  have hy := hi _ hr.stop
  refine ⟨hv,hx.2.1,?_,hx.2.2.1,hy.2.2.1,hx.2.2.2⟩
  have hu := hR.positive hr
  change 0 < D.time p y-D.time p x at hu
  change B.Gains (D.time p y-D.time p x) (B.amount (g p) (D.time p x,D.time p y)) A.cap
  apply B.gains_of_charge hu.le
  rw [B.charge_gain hn _ (sub_nonneg.mp hu.le),div_lt_iff₀ hn]
  have ht := abs_sub_le (B.gain (g p) (D.time p y)) L (B.gain (g p) (D.time p x))
  rw [abs_sub_comm L] at ht
  exact ht.trans_lt ((add_lt_add hy.1 hx.1).trans_eq (add_halves _))

end Hilbert16.Interior.Scene


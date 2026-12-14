module

public import Hilbert16.Interior.SceneKernel
public import Hilbert16.Interior.SceneLimited

@[expose] public section

/-! # Regular nonzero limiting fields produce actual passage rules -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal

variable {d : ℕ} {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ} {b : Bool}

theorem speed_sub (x : Point (RegularField d)) (v : Plane) (u : ℝ) :
    speed (fun w => z w-u) x v = speed z x v := by unfold speed; rw [fderiv_sub_const]

theorem LocalFrame.shift (H : LocalFrame U t z b) (u : ℝ) :
    LocalFrame U t (fun x => z x-u) b := by
  refine ⟨H.clock,H.state.map (v := fun z : ℝ => z-u) (Bridge.Code.var.sub (.const u)) (fun _ => analyticAt_id.sub analyticAt_const),
    H.vertical,H.inc,?_⟩
  filter_upwards [H.cross] with x h
  obtain ⟨v,hv,hw⟩ := h
  exact ⟨v,hv,by rw [speed_sub]; exact hw⟩

variable {m : ℕ} {A : Field U m} {N : A.Node} (B : Packet U A.baseGain A.coeffs N.coeffs)

theorem Packet.frame (h : A.trueFor RegularField.V) :
    ∃ b, LocalFrame U B.clock.log A.state.sample b := by
  have hv := (B.equation h).mono fun _ h => h.1
  obtain ⟨b,hb⟩ := B.clock.orientation hv
  exact ⟨b,B.clock.represent_log,A.state.represent,hv,hb,Coordinate.cross _ _⟩

theorem Packet.ordinary (h : A.trueFor RegularField.V)
    (hn : B.kernel ((B.D.point,0),N.y) ≠ 0 ∨ B.weight ≠ 0 ∧ ∃ L, Tendsto B.price U.tested (𝓝 L)) :
    covered U := by
  obtain ⟨b,H⟩ := B.frame h
  let z := fun x => A.state.sample x-N.y
  let Q := B.J → ℂ
  let n := Profiles.count B.J
  let f := fun w : KernelArg Q n => B.kernel ((w.1,w.2.1),w.2.2+N.y)
  let F := box B.D.exponents (fun i => B.D.weight_ne _) B.weight f
  let q := fun a => ((B.D.initial a).1,(B.D.initial a).2,B.amplitude a)
  have ha : AnalyticAt ℝ f (B.D.point,0,0) := by
    let v := fun w : KernelArg Q n => ((w.1,w.2.1),w.2.2+N.y)
    have hv : AnalyticAt ℝ v (B.D.point,0,0) :=
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
        ((analyticAt_snd.comp analyticAt_snd).add analyticAt_const)
    exact B.analytic_kernel.comp_of_eq hv (by simp)
  have he (x) : argument F q B.clock.log z x = ((B.D.current x).1,(B.D.current x).2,z x) := by
    exact Prod.ext rfl (Prod.ext (box_X _ _ _ _ (B.D.initial x.1) _ _) rfl)
  have hz : Tendsto z U.tested (𝓝 0) := by
    simpa only [sub_self] using (A.state.track.lift N.state_limit).sub_const N.y
  have hl : Tendsto (argument F q B.clock.log z) U.tested (𝓝 (B.D.point,0,0)) :=
    (B.D.current_limit.fst_nhds.prodMk_nhds (B.D.current_limit.snd_nhds.prodMk_nhds hz)).congr'
      (.of_forall fun x => (he x).symm)
  have hg (x) : F.gain (q x.1) (B.clock.log x) = B.price x := box_gain ..
  have hv : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      F.gain (q x.1) (B.clock.log x)*F.f (argument F q B.clock.log z x)*speed B.clock.log x (x.1.V x.2) := by
    filter_upwards [B.equation h] with x hx
    rw [he,hg]
    simpa only [F,box,f,Prod.mk.eta,z,sub_add_cancel,speed_sub] using hx.2
  have hr := box_grid B.D.exponents (fun i => B.D.weight_ne _) B.weight f
  rcases hn with hn|⟨hn,L,hL⟩
  · have hn' : F.f (B.D.point,0,0) ≠ 0 := by simpa only [F,box,f,zero_add] using hn
    exact (H.shift N.y).box F q hr ha hn' hl (B.positive.mono fun _ h => h.le) hv
  have hw : 0 < F.r := by
    have he : F.r = |(B.weight:ℝ)| := box_r ..
    rw [he]
    exact abs_pos.mpr (by exact_mod_cast hn)
  exact (H.shift N.y).limited F q hr ha hw hl (hL.congr' (.of_forall fun x => (hg x).symm)) hv

theorem Packet.nonvanishing (h : A.trueFor RegularField.V) (hn : B.kernel ((B.D.point,0),N.y) ≠ 0) :
    covered U := B.ordinary h (.inl hn)

end Hilbert16.Interior.Scene

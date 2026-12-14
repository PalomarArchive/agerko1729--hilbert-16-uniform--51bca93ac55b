module

public import Hilbert16.Interior.SectorPerturb
public import Hilbert16.Interior.SectorMode
public import Hilbert16.Interior.SectorHaloPower
public import Hilbert16.Transfer.Freeze.Shifted

@[expose] public section

/-! Uniform freezing of the whole shifted inner series.
At each active point one branch is bounded on a smaller complex
ball. Only the final charges contribute to the frozen jet error. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.Canvas
open Transfer AnalyticSeries Sector Moving
variable {α β Y Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {i r t : Fin (n+1)} {A B U p M b s : ℝ} {m : Filter β} [m.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {J' : Set Z} {g : Y → Z}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {T : L.Moving m A B U p} {ord : β × ℂ → Y}

variable {P : L.Canvas bg J} {arg : Point n Y → ℂ} {tag : Point n Y → Bool} {a ρ : ℝ}
    [CompleteSpace Z] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

set_option maxHeartbeats 600000 in
theorem Amplitude.inner_freezing (D : P.Amplitude) (H : Row J' b s) (hi : t ≤ i) (hr : i < r)
    (hh : L.dep r) (hc : L.child r ≤ i) (hj : D.j ≤ i) (hd : 0 < ρ) (hs : s ≤ 1) (ha : 0 ≤ a)
    (hm : Mode J t b arg tag) (hg : AnalyticOnNhd ℂ g J) (hm' : MapsTo g J J') (ho : IsOpen J')
    (hb : AnalyticOnNhd ℂ (bg r) J) (hM : ∀ A ≥ M,P.SafeBook A)
    (shape : ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord → P.SafeBook A →
        ∀ᶠ x in T.points 0 (T.zone i),let w := T.point ord x
          arg w ∈ (half (tag w) b).region ∧ 1 ≤ ‖arg w‖ ∧ Envelope s (ρ*T.modulus r x+1) (arg w) (D.value w)) :
    L.FreezingOn M bg J i (fun w => H.read (tag w) (ρ*‖w.1 r‖-a) (arg w) (D.value w) (g w.2)) := by
  let W := fun σ k w => D.value w ^ k * H.fn σ k (arg w,g w.2)
  refine FreezingOn.shifted (W:=W) (P.positive (hM M le_rfl)) hh hr hc hb hd ha H.pos.le hm.stationary ?_ ?_
  · intro z hz
    unfold Gevrey.realize depRadius W Row.read
    simp only [hz.depScale hh hc,(hm.lower hi z).1,(hm.lower hi z).2,D.lower_value hj z]
    rfl
  intro β m _ A B U p T ord K hA h
  filter_upwards [TestPath.small_parameters one_pos] with e he
  have hA' := hM A hA
  obtain ⟨R,hR,hc'⟩ := order_bound h (P.positive hA') hh hc hb ρ e
  refine ⟨R+3,by linarith,?_⟩
  have hv := (T.halo_iff _ _ _).mp ((hm.around hi h e).and (ordinary_halo hg hm' ho h i e))
  have hu := T.active_zone i e 0
  filter_upwards [hm.tag_at (hr.trans_le (Fin.le_last _)) he,hc',D.ball hj h hA' e,hv,
    (shape T h hA').filter_mono hu,((T.re_large i 0).eventually_ge_atTop 0).filter_mono hu] with x htag hN hD hv hx hx'
  let z := T.point ord x
  let y := lowerPoint i z
  let u := 1+T.re i x
  have hu' : 1 ≤ u := le_add_of_nonneg_right hx'
  have hv' : Real.exp (-u) ≤ Real.exp (-T.re i x) := Real.exp_le_exp.mpr (by unfold u; linarith)
  have hv'' : Real.exp (-((R+3)*u)) ≤ Real.exp (-T.re i x) := le_trans (Real.exp_le_exp.mpr
    (by linarith [mul_nonneg hR (zero_le_one.trans hu')])) hv'
  refine ⟨htag,fun k hk => ?_⟩
  have hindex : (k:ℝ) < ρ*T.modulus r x+1 := by rw [T.modulus_eq]; linarith
  have ht (w : Point n Y) (hw : w ∈ closedBall y (Real.exp (-((R+3)*u)))) :
      AnalyticAt ℂ (W (tag z) k) w ∧ ‖W (tag z) k w‖ ≤ Gevrey.geom H.B k := by
    have hw' := closedBall_subset_closedBall hv'' hw
    obtain ⟨⟨harg,hsect,hsize,hmov⟩,hg,hy⟩ := hv w hw'
    have hm := hD.exp_change hu' hR hv' hw
    rw [D.lower_value hj] at hm
    have hgap : ‖D.value w-D.value z‖*(1+2*(k:ℝ)) ≤ 1 := by
      have hupper : 1+2*(k:ℝ) ≤ Real.exp (R*u) := by unfold u; linarith
      refine (mul_le_mul hm hupper (by positivity) (by positivity)).trans_eq ?_
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    have hhol := H.hol (tag z) k (arg w,g w.2) ⟨hsect,hy⟩
    exact ⟨((hD.hol w hw').fun_pow k).mul (hhol.comp_of_eq (harg.prod (hg.comp_of_eq analyticAt_snd rfl)) rfl),
      H.shifted_piece hsect hy (hx.2.2.move hs hx.2.1 hsize hmov hindex hgap)⟩
  exact ⟨fun w hw => (ht w hw).1,fun w hw => (ht w hw).2⟩

end Hilbert16.Flags.Layout.Canvas

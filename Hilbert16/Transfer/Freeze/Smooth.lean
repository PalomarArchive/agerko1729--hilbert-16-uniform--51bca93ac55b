module

public import Hilbert16.Transfer.Freeze.Shifted
public import Hilbert16.Transfer.Relative.Approx

@[expose] public section

/-! Freezing a sectorial column with locally uniform bounds near the
ordinary sample set. The sample set itself may have empty interior. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer AnalyticSeries
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {i t : Fin (n+1)} {δ M : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {G : ℕ → Y → ℂ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

theorem FreezingOn.smooth (F : Relative.Column J G) (ht : L.dep t) (hi : L.child t ≤ i) (hu : i < t)
    (hd : 0 < δ) (hs : F.K*δ ≤ 1/4)
    (hl : ∀ y ∈ J,∀ᶠ z in 𝓝 y,∀ k,AnalyticAt ℂ (G k) z ∧ ‖G k z‖ ≤ Gevrey.major (2*F.C) (3/2*F.K) k)
    (ha : AnalyticOnNhd ℂ (bg t) J) (hM : 0 < M) :
    L.FreezingOn M bg J i (fun w => Gevrey.truncate (δ*‖w.1 t‖) (fun k => G k w.2*(w.1 t)⁻¹^k)) := by
  let Q := L.depScale bg t
  let W := fun (_ : Bool) (k : ℕ) (w : Point n Y) => G k w.2 / Q w ^ k
  have hC : 0 ≤ 2*F.C := mul_nonneg zero_le_two F.pref
  refine FreezingOn.shifted (W:=W) (tag:=fun _ => true) hM ht hu hi ha hd (le_refl 0) hC (fun _ _ => rfl) ?_ ?_
  · intro z hz
    unfold Gevrey.realize depRadius W Q
    simp only [hz.depScale ht hi,sub_zero,inv_pow,div_eq_mul_inv]
    rfl
  intro β m _ A B U p T ord K _ h
  refine .of_forall fun e => ⟨1,zero_le_one,?_⟩
  have hq := (h.scale_ratio i e ht hi ha).norm
  rw [norm_one] at hq
  have hy : ∀ᶠ v in T.halo ord i e,
      AnalyticAt ℂ (bg t) v.2.2 ∧ ∀ k,AnalyticAt ℂ (G k) v.2.2 ∧ ‖G k v.2.2‖ ≤ Gevrey.major (2*F.C) (3/2*F.K) k :=
    h.band.halo_compact i e fun _ _ y h' _ hy => hy.eventually ((ha y (h.subset h')).eventually_analyticAt.and (hl y (h.subset h')))
  have hh := (hq.eventually (eventually_ge_nhds (by norm_num : (1:ℝ)/2<1))).and hy
  filter_upwards [(T.halo_iff _ _ _).mp hh] with x hx
  refine ⟨.rfl,fun k hk => ?_⟩
  let X := ‖T.Z t x‖
  have hp : 0 < X := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hr : Real.exp (-(1*(1+T.re i x))) ≤ Real.exp (-T.re i x) := Real.exp_le_exp.mpr (by linarith)
  have hb (w : Point n Y) (hw : w ∈ closedBall (lowerPoint i (T.point ord x)) (Real.exp (-(1*(1+T.re i x))))) :
      AnalyticAt ℂ (W true k) w ∧ ‖W true k w‖ ≤ Gevrey.geom (2*F.C) k := by
    obtain ⟨hv,hh,hy⟩ := hx w (closedBall_subset_closedBall hr hw)
    rw [norm_div,le_div_iff₀ hp] at hv
    have hQ : AnalyticAt ℂ Q w := (affine_analytic hh).cexp
    refine ⟨((hy k).1.comp_of_eq analyticAt_snd rfl).div (hQ.fun_pow k) (pow_ne_zero _ (Complex.exp_ne_zero _)),?_⟩
    have hK := F.base
    refine (Gevrey.major_div (by norm_num : (0:ℝ)<1/2) hp (hy k).2 hv).trans (Gevrey.major_geom hC (by positivity) ?_)
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hk hK,mul_le_mul_of_nonneg_right hs hp.le]
  exact ⟨fun w hw => (hb w hw).1,fun w hw => (hb w hw).2⟩

end Hilbert16.Flags.Layout

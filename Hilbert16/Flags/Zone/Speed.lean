module

public import Hilbert16.Flags.Zone.Motion

@[expose] public section

/-! The relative speed at nearby real centres is stable. For a
dependent scale it is asymptotic to the speed of its child times
the exponential weight of the child and a positive constant. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p q : ℝ} {i j : Fin (n+1)} {d : ℕ}
  {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K : Set Y}

namespace Attains
variable (S : P.Attains bg K)

def realScene : L.TargetFamily m B (Y := Y) :=
  ⟨P.anchor,fun x => (P.place x).re,P.far,P.lower,P.background,fun x => S.line (x,(P.place x).re)⟩

def atReal : S.realScene.Attains bg K :=
  ⟨S.test,S.line,S.real,S.control,S.margin,S.matchAt.mono fun _ h => ⟨⟨h.1.center,h.1.center,h.1.speed⟩,rfl⟩⟩

lemma real_bounds (i : Fin (n+1)) : S.realScene.ForwardBounds i :=
  S.atReal.forward_bounds (.of_forall fun _ => by simp [realScene])

include S
lemma grows (i : Fin (n+1)) : Tendsto (P.speed i) m atTop := (S.real_bounds i).grows i

lemma dep_speed (hi : L.dep i) :
    Tendsto (fun x => P.speed i x/(P.weight (L.child i) x*P.speed (L.child i) x)) m (𝓝 (L.coeff i (L.child i))) := by
  obtain ⟨M,hM⟩ := S.control B
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := P.front_packets (Metric.tendsto_nhds.mp ((P.front.forward_smooth M).dep_D_ratio hi) ε hε)
  filter_upwards [ht,hM,P.lower,S.rates,S.matchAt] with x ht hm hl hr he
  simp only [weight,← hr,← he.1.ray]
  exact ht _ hm hl
end Attains

namespace MotionGap
variable (h : P.MotionGap U δ) (S : P.Attains bg K) {J : Set Y} (T : U.Attains bg J)
include h

omit [l.NeBot] in
lemma realScene : S.realScene.MotionGap T.realScene δ := by
  refine ⟨h.anchor,IsBigO.trans ?_ h.place,h.center,h.center⟩
  refine IsBigO.of_bound' (.of_forall fun x => ?_)
  change ‖((U.place x).re:ℂ) - (P.place x).re‖ ≤ ‖U.place x-P.place x‖
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact Complex.abs_re_le_norm (U.place x-P.place x)

include S T
lemma weight_ratio (hd : Tendsto (P.speed i * δ) m (𝓝 0)) :
    Tendsto (fun x => U.weight i x/P.weight i x) m (𝓝 1) := by
  have ht := (h.realScene S T).path_difference S.atReal (.of_forall fun _ => by simp [Attains.realScene]) hd le_rfl
  have hu := Real.continuous_exp.continuousAt.tendsto.comp
    (Complex.continuous_re.continuousAt.tendsto.comp (ht.trans_tendsto hd))
  simpa only [Real.exp_zero,Complex.zero_re,comp_def,Pi.sub_apply,Complex.sub_re,Real.exp_sub,path,Attains.realScene,weight,realPath] using hu

omit T in
lemma free_speed (hi : ¬L.dep i) (hd : Tendsto (P.speed i * δ) m (𝓝 0)) :
    Tendsto (fun x => U.speed i x/P.speed i x) m (𝓝 1) := by
  have he := ((isBigO_refl (P.speed i) m).mul h.place.norm_left).trans_tendsto hd
  have ht : Tendsto (fun x => P.speed i x/U.speed i x-1) m (𝓝 0) := by
    have hv := he.const_mul 4
    rw [mul_zero] at hv
    refine squeeze_zero_norm' ?_ hv
    obtain ⟨M,hM⟩ := S.control B
    filter_upwards [P.front.forward_rates M,hM,P.front_lower,U.lower,S.rates,
      (S.grows i).eventually_ge_atTop 1,he.eventually_le_const one_pos] with x hr hm hl hu hs hp he
    have hx : ‖U.place x-P.place x‖ ≤ 1 :=
      (le_mul_of_one_le_left (norm_nonneg _) hp).trans he
    have hu' := P.step hu (show (P.place x).re-1 ≤ (U.place x).re by
      have hs := neg_le_of_abs_le ((Complex.abs_re_le_norm (U.place x-P.place x)).trans hx)
      rw [Complex.sub_re] at hs
      linarith)
    have hp := zero_lt_one.trans_le hp
    have ha : L.realPath (U.anchor x) (U.background x) i = L.realPath (P.anchor x) (S.test x) i := by
      rw [h.anchor]
      exact funext fun v => congrArg Complex.re (L.free_path_independent _ _ _ _ hi)
    have hq := PointRate.reciprocal_lip (F := L.realPath (P.anchor x) (S.test x) i)
      (fun u h => (hr _ (P.front_test hm) u h i).1) hl hu'
    have hb : (U.speed i x)⁻¹ = (L.rate (P.anchor x) (S.test x) i (U.place x).re)⁻¹ := by
      unfold speed rate
      rw [ha]
    rw [Real.norm_eq_abs,div_eq_mul_inv,← mul_inv_cancel₀ hp.ne',← mul_sub,abs_mul,abs_of_pos hp]
    have hv : |(U.speed i x)⁻¹ - (P.speed i x)⁻¹| ≤ 4*‖U.place x-P.place x‖ := by
      rw [hb,← hs]
      exact hq.trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (U.place x-P.place x)) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hv hp.le).trans_eq (mul_left_comm _ _ _)
  have hh := (tendsto_sub_nhds_zero_iff.mp ht).inv₀ one_ne_zero
  simpa only [inv_one,inv_div] using hh

theorem speed_ratio (hd : Tendsto (P.speed i * δ) m (𝓝 0)) :
    Tendsto (fun x => U.speed i x/P.speed i x) m (𝓝 1) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : L.dep i
    · let j := L.child i
      have hj := L.child_lt hi
      have he : Tendsto (P.speed j * δ) m (𝓝 0) := ((S.real_bounds i).smaller hj.le).trans_tendsto hd
      have hl := (T.dep_speed hi).div (S.dep_speed hi) (L.coeff_pos hi).ne'
      rw [div_self (L.coeff_pos hi).ne'] at hl
      have hh := (hl.mul (h.weight_ratio S T he)).mul (ih j hj he)
      simp only [mul_one] at hh
      refine hh.congr' ?_
      filter_upwards [(S.grows i).eventually_gt_atTop 0,(S.grows j).eventually_gt_atTop 0,
        (T.grows j).eventually_gt_atTop 0] with x hi hj hk
      have hp : 0 < P.weight j x := Real.exp_pos _
      have hq : 0 < U.weight j x := Real.exp_pos _
      change U.speed i x / (U.weight j x*U.speed j x) / (P.speed i x / (P.weight j x * P.speed j x)) *
        (U.weight j x/P.weight j x) * (U.speed j x/P.speed j x) = _
      field_simp
    exact h.free_speed S hi hd

end MotionGap
end Hilbert16.Flags.Layout.TargetFamily

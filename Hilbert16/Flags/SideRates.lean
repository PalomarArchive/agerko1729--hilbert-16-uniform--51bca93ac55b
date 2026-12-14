module

public import Hilbert16.Flags.SideAtom
public import Hilbert16.Flags.ModelFamily

@[expose] public section

/-! Transfer actions remain in the logarithmic cone near the
moving side. Their real parts have the sharp limiting lower rate
on the filter of arbitrarily wide buffers. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}

lemma Moving.flank_narrow {β : Type} {m : Filter β} [m.NeBot] {A B U p δ : ℝ}
    (T : L.Moving m A B U p) (i k) (hd : 0 < δ) :
    ∀ᶠ x in T.flank i k, T.re i x ≤ δ * T.modulus i x := by
  have h := T.flank_le i k
  have hr := h.trans (T.sectors k i)
  filter_upwards [(T.here _ _).filter_mono h,T.flank_ratio i k one_pos,(T.log_error i k).filter_mono hr,
    ((T.val_large i k _).eventually_ge_atTop (2*Real.exp 1/δ)).filter_mono h] with x hx hs hw hv
  let D := T.D x.1
  have hu := (T.back _ _).le.trans hx.2
  let d := L.rate (T.a x.1) (T.b x.1) i x.2.re
  have hp : 0 < d := D.rate_pos i hu
  have hv' : T.val i x / 2 ≤ d := (D.logRate i).lower _ hu
  rw [div_le_iff₀ hd] at hv
  have ht : Real.exp 1 ≤ δ * d := by linarith only [hv,mul_le_mul_of_nonneg_right hv' hd.le]
  have hm : Real.exp (T.val i x) ≤ Real.exp 1 * T.modulus i x := by
    rw [Moving.modulus,← Real.exp_add,Real.exp_le_exp]
    linarith [(abs_le.mp hw).1]
  rw [one_mul] at hs
  refine hs.trans ?_
  change Real.exp (T.val i x)/d ≤ _
  rw [div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ T.modulus i x from (Real.exp_pos _).le),hm]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} (P : L.Model bg J)

theorem Model.side_rates : One.Rates (L.sideFilter bg J P.r) (height P.r)
    (fun w => ‖coord P.r w‖) P.action P.ρ := by
  let k := L.sideFilter bg J P.r
  have hq : ∀ᶠ w in k, P.ρ/2*‖coord P.r w‖ ≤ ‖P.action w‖ ∧ ‖P.action w‖ ≤ 2*P.ρ*‖coord P.r w‖ := by
    refine ⟨0,?_⟩
    filter_upwards [] with A β m _ B U p T ord K hi
    obtain ⟨C,hC⟩ := P.ordinary hi
    have he := T.action_shape P.c P.rate (T.sectors 0 P.r) (hC.bound.filter_mono (T.zone_le (Fin.zero_le P.r) 0))
    filter_upwards [he.filter_mono (T.flank_le P.r 0)] with x hx
    rw [← P.action_read,T.modulus_eq] at hx
    exact hx
  refine ⟨P.rate,L.side_large bg J _ le_rfl,hq,?_,?_,?_⟩
  · intro c hc
    refine ⟨0,?_⟩
    let M := ∑ j ∈ Finset.Iio P.r, |P.c j|
    filter_upwards [eventually_gt_atTop (M/(P.ρ-c)),eventually_gt_atTop 0] with A ha hA β m _ B U p T ord K hi
    have ht : c + M/A < P.ρ := by
      have hs : M/A < P.ρ-c := (div_lt_iff₀ hA).mpr (by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hc)).mp ha)
      linarith
    obtain ⟨C,hC⟩ := P.ordinary hi
    exact (T.action_lower P.c hA ht (hC.bound.filter_mono (T.zone_le (Fin.zero_le P.r) 0))).filter_mono (T.flank_le _ _)
  · intro a ha
    refine ⟨2*P.ρ,?_⟩
    have he : ∀ᶠ w in k, ‖coord P.r w‖ ≤ Real.exp (a * height P.r w) := by
      refine ⟨0,?_⟩
      filter_upwards [] with A β m _ B U p T ord K hi
      filter_upwards [(T.log_small P.r 0 ha).filter_mono (T.flank_le _ _)] with x hx
      change ‖T.Z P.r x‖ ≤ Real.exp (a*T.re P.r x)
      rw [← T.modulus_eq]
      exact Real.exp_le_exp.mpr hx
    filter_upwards [hq,he] with x h he
    rw [neg_mul,sub_neg_eq_add,Real.exp_add]
    exact h.2.trans (mul_le_mul (by linarith [Real.add_one_le_exp (2*P.ρ)]) he (norm_nonneg _) (Real.exp_pos _).le)
  intro d hd
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  filter_upwards [T.flank_narrow P.r 0 hd] with x hx
  rw [T.modulus_eq] at hx
  exact hx

end Hilbert16.Flags.Layout



module

public import Hilbert16.Flags.TrialDifference

@[expose] public section

/-! A quadratic rate loss suffices for stability of the
positive cosine margin all the way to a turning angle. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {i : Fin (n+1)} {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}

lemma phase_survives {x y : ℂ} {s t ε : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hx : |x.im| ≤ Real.pi/2) (hm : t+ε ≤ s*Real.cos x.im) (he : s*‖y-x‖ ≤ ε) :
    |y.im| ≤ Real.pi/2 ∧ t ≤ s*Real.cos y.im := by
  have hf := (cos_right_angle (abs_nonneg _) hx).2
  rw [Real.cos_abs] at hf
  have hw : |y.im-x.im| ≤ ‖y-x‖ := Complex.abs_im_le_norm (y-x)
  have hd : ‖y-x‖ ≤ Real.cos x.im := by
    apply le_of_mul_le_mul_left _ hs
    linarith
  have hp := (Real.abs_cos_sub_cos_le y.im x.im).trans hw
  have hq := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 hs.le
  exact ⟨by linarith [abs_sub_abs_le_abs_sub y.im x.im],by linarith⟩

theorem ForwardBounds.robust (h : P.ForwardBounds i)
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hs : U.speed i =ᶠ[m] P.speed i)
    (hb : ∀ j,L.dep j → (fun x => U.background x j (U.place x) - P.background x j (P.place x)) =O[m] δ)
    (hd : Tendsto (P.speed i * (P.speed i * δ)) m (𝓝 0)) {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i (t+ε)) :
    ∀ᶠ x in m,U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i t := by
  have hu := (h.constant (δ := P.speed i * δ) i).trans_tendsto hd
  have hf := h.difference ha hp hb hu le_rfl
  have hn : (fun x => ‖U.path i x - P.path i x‖) =O[m] (P.speed i * δ) := hf.norm_left
  have hh := ((isBigO_refl (P.speed i) m).mul hn).trans_tendsto hd
  filter_upwards [hs,hc,hh.eventually_le_const he,(h.grows i).eventually_gt_atTop 0] with x hs hc he hv
  obtain ⟨hy,hm⟩ := phase_survives hv ht hc.1.2.2 hc.2 he
  refine ⟨⟨?_,?_,hy⟩,?_⟩
  · rw [hp];exact hc.1.1
  · change |(U.place x).im| * U.speed i x ≤ 2
    rw [hs,hp]
    exact hc.1.2.1
  change t ≤ U.speed i x*Real.cos (U.path i x).im
  rw [hs]
  exact hm

theorem ForwardBounds.height_loss (h : P.ForwardBounds i)
    (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
    (ht : Tendsto (fun x => (P.place x).im) m (𝓝 0)) (d : ℕ) :
    Tendsto (P.speed i * (P.speed i * (fun x => |(P.place x).im|^(d+3)))) m (𝓝 0) := by
  have hv : (fun x => (|(P.place x).im| * P.speed i x)^2) =O[m] (fun _ => (1:ℝ)) := by
    refine IsBigO.of_bound 4 ?_
    filter_upwards [hw,(h.grows i).eventually_ge_atTop 0] with x hw hs
    rw [norm_one,mul_one,Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hs) hw 2).trans_eq (by norm_num)
  let f := fun x => |(P.place x).im|^(d+1)
  have he : Tendsto f m (𝓝 0) := by simpa [f] using ht.abs.pow (d+1)
  refine ((hv.mul (isBigO_refl f m)).congr ?_ (fun _ => one_mul _)).trans_tendsto he
  intro x
  change (|(P.place x).im| * P.speed i x)^2 * |(P.place x).im|^(d+1) =
    P.speed i x * (P.speed i x * |(P.place x).im|^(d+3))
  rw [show d+3 = (d+1)+2 by omega,pow_add _ (d+1)]
  ring

end Hilbert16.Flags.Layout.TargetFamily



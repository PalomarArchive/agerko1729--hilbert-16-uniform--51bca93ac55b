module

public import Hilbert16.Flags.Zone.Speed

@[expose] public section

/-! Perturbing a sector preserves its width with strict margin.
A fixed loss in the product of speed and cosine is allowed. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p q : ℝ} {i j : Fin (n+1)} {d : ℕ}
  {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K : Set Y}

variable {J : Set Y} (S : P.Attains bg K) (T : U.Attains bg J)
include S

lemma Attains.width_reserve (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
    (hv : ∀ᶠ x in m,|(P.path i x).im| ≤ Real.pi/2) :
    ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 7/4 := by
  obtain ⟨M,hM⟩ := S.control B
  obtain ⟨R,_,hR⟩ := P.front_estimate M 2 1 (le_refl i)
  filter_upwards [(hR (1/100) (by norm_num)),P.lower,hw,hv,S.rates,S.matchAt,hM,
    (S.grows i).eventually_gt_atTop 0] with x hx hl hw hv hr he hm hp
  have hs : P.place x ∈ L.angularStrip (P.anchor x) (S.test x) i B 2 :=
    ⟨hl,by simp only [hr,le_div_iff₀ hp];exact hw⟩
  have hd := (hx _ hm hs).phase_error
  rw [he.1.path,hr] at hd
  change |(P.path i x).im-(P.place x).im * P.speed i x| ≤ _ at hd
  have ht := abs_sub_abs_le_abs_sub ((P.place x).im * P.speed i x) (P.path i x).im
  rw [abs_sub_comm,abs_mul,abs_of_pos hp] at ht
  linarith [Real.pi_lt_d2]

namespace MotionGap
variable (h : P.MotionGap U δ)
include h T
lemma width (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
    (hv : ∀ᶠ x in m,|(P.path i x).im| ≤ Real.pi/2) (hd : Tendsto (P.speed i * δ) m (𝓝 0)) :
    ∀ᶠ x in m,|(U.place x).im| * U.speed i x < 2 := by
  have ht := ((isBigO_refl (P.speed i) m).mul h.place.norm_left).trans_tendsto hd
  filter_upwards [S.width_reserve hw hv,(h.speed_ratio S T hd).eventually_le_const (by norm_num : (1:ℝ) < 21/20),
    ht.eventually_le_const (by norm_num : (0:ℝ) < 1/16),(S.grows i).eventually_gt_atTop 0] with x hw hr ht hp
  rw [div_le_iff₀ hp] at hr
  change P.speed i x * ‖U.place x - P.place x‖ ≤ 1/16 at ht
  have ha := (abs_sub_abs_le_abs_sub (U.place x).im (P.place x).im).trans (Complex.abs_im_le_norm (U.place x-P.place x))
  linarith [mul_le_mul_of_nonneg_right ha hp.le,mul_le_mul_of_nonneg_left hr (abs_nonneg (U.place x).im)]

lemma core {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε)
    (hd : Tendsto (P.speed i * (P.speed i * δ)) m (𝓝 0))
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i ε) :
    ∀ᶠ x in m,U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i t := by
  have hw := hc.mono fun _ hx => hx.1.2.1
  have hv := hc.mono fun _ hx => hx.1.2.2
  have hs : Tendsto (P.speed i * δ) m (𝓝 0) := ((S.forward_bounds hw).constant i).trans_tendsto hd
  have hb := ((isBigO_refl (P.speed i) m).mul (h.path_difference S hw hs le_rfl).norm_left).trans_tendsto hd
  let a := (t+ε)/2
  have ha : t < a := by unfold a; linarith
  have h₁ : 0 < a := ht.trans_lt ha
  have h₂ : 0 < ε-a := by unfold a; linarith
  filter_upwards [U.lower,hc,h.width S T hw hv hs,(S.grows i).eventually_gt_atTop 0,
    hb.eventually_le_const h₂,(h.speed_ratio S T hs).eventually_const_le ((div_lt_one h₁).mpr ha)]
    with x hl hc hw hp hb hr
  have hh : a+(ε-a) ≤ P.speed i x*Real.cos (P.path i x).im := by rw [add_sub_cancel]; exact hc.2
  obtain ⟨hθ,hc⟩ := phase_survives hp h₁.le hc.1.2.2 hh hb
  have hv : 0 ≤ Real.cos (U.path i x).im := by
    exact nonneg_of_mul_nonneg_right (h₁.le.trans hc) hp
  refine ⟨⟨hl,hw.le,hθ⟩,?_⟩
  change t ≤ U.speed i x * Real.cos (U.path i x).im
  calc
    _ = t/a*a := (div_mul_cancel₀ t h₁.ne').symm
    _ ≤ t/a*(P.speed i x*Real.cos (U.path i x).im) := mul_le_mul_of_nonneg_left hc (div_nonneg ht h₁.le)
    _ ≤ _ := by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hr) hv

end MotionGap
end Hilbert16.Flags.Layout.TargetFamily

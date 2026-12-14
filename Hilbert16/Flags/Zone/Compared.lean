module

public import Hilbert16.Flags.Zone.Tiny

@[expose] public section

/-! Stability of the compensated weights, including a higher
dependent coordinate evaluated below its own band. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.TargetFamily.TinyMove
open Expansion
variable {α β Y Z : Type} {l : Filter α} {m s e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B C : ℝ} {i j : Fin (n+1)}
  {P : L.TargetFamily m B (Y:=Y)} {Q : L.TargetFamily s C (Y:=Z)}
  (h : P.TinyMove Q e i) (S : P.CoordinateBudget e i)

private lemma angle_compare {a b : ℂ} (ha : 2 ≤ a.re) (he : ‖b-a‖ ≤ 1) :
    0 ≤ b.re/‖b‖ ∧ 0 ≤ a.re/‖a‖ ∧
    b.re/‖b‖ ≤ 4*(a.re/‖a‖) ∧ a.re/‖a‖ ≤ 4*(b.re/‖b‖) := by
  have hl := (Complex.abs_re_le_norm (b-a)).trans he
  have hn := (abs_norm_sub_norm_le b a).trans he
  rw [Complex.sub_re,abs_le] at hl
  rw [abs_le] at hn
  have hb : 1 ≤ b.re := by linarith [hl.1]
  have hs := Complex.re_le_norm a
  have ht := Complex.re_le_norm b
  have ha' : 0 < ‖a‖ := by linarith
  have hb' : 0 < ‖b‖ := by linarith
  refine ⟨by positivity,by positivity,?_,?_⟩
  · rw [← mul_div_assoc,div_le_div_iff₀ hb' ha']
    nlinarith only [mul_le_mul (show b.re ≤ 2*a.re by linarith [hl.2])
      (show ‖a‖ ≤ 2*‖b‖ by linarith [hn.1]) ha'.le (by linarith)]
  rw [← mul_div_assoc,div_le_div_iff₀ ha' hb']
  nlinarith only [mul_le_mul (show a.re ≤ 2*b.re by linarith [hl.1])
    (show ‖b‖ ≤ 2*‖a‖ by linarith [hn.2]) hb'.le (by linarith)]

include h S
theorem modulus (hj : L.dep j) (hc : L.child j ≤ i) :
    ∀ᶠ x in e,‖(Q.point x).1 j‖ ≤ 2*‖(P.point x).1 j‖ ∧ ‖(P.point x).1 j‖ ≤ 2*‖(Q.point x).1 j‖ := by
  have he := (h.log_decay S hj hc).tendsto (S.large i le_rfl)
  have hlog : ‖(0:ℂ)‖ < Real.log 2 := by rw [norm_zero];exact Real.log_pos (by norm_num)
  filter_upwards [he.norm.eventually_le_const hlog] with x hx
  have hu := (Complex.abs_re_le_norm (Q.path j x-P.path j x)).trans hx
  rw [Complex.sub_re,abs_le] at hu
  have hb (a b : ℂ) (he : a.re ≤ Real.log 2 + b.re) : ‖Complex.exp a‖ ≤ 2*‖Complex.exp b‖ := by
    simpa only [Complex.norm_exp,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] using Real.exp_le_exp.mpr he
  exact ⟨hb (Q.path j x) (P.path j x) (by linarith [hu.2]),hb (P.path j x) (Q.path j x) (by linarith [hu.1])⟩

theorem weights (hj : L.dep j) (hc : L.child j ≤ i) (t : Option (Fin (n+1))) (ht : ∀ k ∈ t,k ≤ i) :
    ∀ᶠ x in e,compensated j t (Q.point x) ≤ 8*compensated j t (P.point x) ∧
      compensated j t (P.point x) ≤ 8*compensated j t (Q.point x) := by
  have ha := h.modulus S hj hc
  cases t with
  | none =>
    filter_upwards [ha] with x hx
    simp only [compensated,Option.elim_none,mul_one]
    constructor <;> linarith [hx.1,hx.2,norm_nonneg ((P.point x).1 j),norm_nonneg ((Q.point x).1 j)]
  | some k =>
    have hk := ht k (by simp)
    have he := (h.lower S hk).tendsto (S.large i le_rfl)
    filter_upwards [ha,he.norm.eventually_le_const (by norm_num : ‖(0:ℂ)‖ < 1),
      (S.large k hk).eventually_ge_atTop 2] with x hx he ht
    obtain ⟨hr,hs,hu,hv⟩ := angle_compare (a:=(P.point x).1 k) (b:=(Q.point x).1 k) ht he
    simp only [compensated,Option.elim_some]
    constructor
    · exact (mul_le_mul hx.1 hu hr (by positivity)).trans_eq (by ring)
    exact (mul_le_mul hx.2 hv hs (by positivity)).trans_eq (by ring)

end Hilbert16.Flags.Layout.TargetFamily.TinyMove

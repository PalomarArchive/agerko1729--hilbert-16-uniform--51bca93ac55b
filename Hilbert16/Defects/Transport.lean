module

public import Hilbert16.Defects.Rate

@[expose] public section

/-! Transport of a speed and of the exponential gap factor, §§5.4–5.5. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

lemma abs_difference_scaled {f g f' g' : ℝ → ℝ} {u v C : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Icc u v, HasDerivAt g (g' x) x)
    (h : ∀ x ∈ Icc u v, |f' x| ≤ C * g' x) :
    |f v - f u| ≤ C * (g v - g u) := by
  have h₁ := difference_le huv hf hg fun x hx => (abs_le.mp (h x hx)).2
  have h₂ := difference_le (f := -f) (f' := -f') huv (fun x hx => (hf x hx).neg) hg
    (fun x hx => neg_le.mp (abs_le.mp (h x hx)).1)
  exact abs_le.mpr ⟨by dsimp at h₂; linarith, h₁⟩

variable {S : Set ℝ} (τ g : Rate S) {u v : ℝ}

lemma rate_transport (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v)
    (hwindow : τ.val v - τ.val u ≤ Real.sqrt (τ.val v) / 8)
    (hg : g.val v ≤ τ.val v ^ 4) :
    |Real.log (g.speed v) - Real.log (g.speed u)| ≤
      8 / Real.sqrt (τ.val v) * (τ.val v - τ.val u) := by
  have hsub := hs.ordConnected.out hu hv
  let X := Real.sqrt (τ.val v)
  have hp : 0 < X := Real.sqrt_pos.mpr (τ.pos hv)
  have hx : X ^ 2 = τ.val v := Real.sq_sqrt (τ.pos hv).le
  have h₁ : 1 ≤ X := by nlinarith [τ.large v hv]
  have h₂ : τ.val v / 2 ≤ τ.val u := by
    change τ.val v - τ.val u ≤ X / 8 at hwindow
    nlinarith
  apply abs_difference_scaled (f := fun x => Real.log (g.speed x))
    (f' := fun x => g.acc x / g.speed x) huv
    (fun x hx => (g.second x (hsub hx)).log (g.speed_pos (hsub hx)).ne')
    (fun x hx => τ.first x (hsub hx))
  intro x hm
  have hh := hsub hm
  have hl := h₂.trans (τ.mono hs hu hh hm.1)
  have hr : eighth (g.val x) ≤ X :=
    eighth_le_sqrt (g.pos hh).le (τ.pos hv).le ((g.mono hs hh hv hm.2).trans hg)
  calc
    _ ≤ 2 * eighth (g.val x) := g.acc_speed hh
    _ ≤ 2 * X := by linarith
    _ ≤ 8 / X * τ.speed x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      nlinarith [τ.lower x hh]

lemma rate_compare (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v)
    (hwindow : τ.val v - τ.val u ≤ Real.sqrt (τ.val v) / 8)
    (hg : g.val v ≤ τ.val v ^ 4) :
    g.speed u ≤ Real.exp 1 * g.speed v ∧ g.speed v ≤ Real.exp 1 * g.speed u := by
  have h := rate_transport τ g hs hu hv huv hwindow hg
  have h' : |Real.log (g.speed v) - Real.log (g.speed u)| ≤ 1 := by
    refine h.trans ?_
    rw [div_mul_eq_mul_div, div_le_one (Real.sqrt_pos.mpr (τ.pos hv))]
    linarith
  obtain ⟨hl,hr⟩ := abs_le.mp h'
  rw [← Real.exp_log (g.speed_pos hu), ← Real.exp_log (g.speed_pos hv), ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> linarith

lemma gap_loss (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v)
    (hwindow : τ.val v - τ.val u ≤ Real.sqrt (τ.val v) / 8)
    (hg : g.val v ≤ τ.val v ^ 4) :
    g.val v - g.val u ≤ Real.exp 2 * (g.speed v / τ.speed v) * (τ.val v - τ.val u) := by
  have hsub := hs.ordConnected.out hu hv
  refine difference_le huv (fun x hx => g.first x (hsub hx)) (fun x hx => τ.first x (hsub hx)) ?_
  intro x hx
  have hh := hsub hx
  have hw : τ.val v - τ.val x ≤ Real.sqrt (τ.val v) / 8 := by linarith [τ.mono hs hu hh hx.1]
  have h₁ := (rate_compare τ g hs hh hv hx.2 hw hg).1
  have h₂ := (rate_compare τ τ hs hh hv hx.2 hw
    (le_self_pow₀ (by linarith [τ.large v hv]) (by norm_num))).2
  have h₃ := mul_le_mul h₁ h₂ (τ.speed_pos hv).le (mul_nonneg (Real.exp_pos _).le (g.speed_pos hv).le)
  rw [show Real.exp 2 * (g.speed v / τ.speed v) * τ.speed x =
    (Real.exp 1 * g.speed v * (Real.exp 1 * τ.speed x)) / τ.speed v by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring]
  exact (le_div_iff₀ (τ.speed_pos hv)).mpr h₃

/-- Only the adjacent gap needs the logarithmic differential inequality. -/
lemma central_transport {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S)
    (hadj : ∀ x ∈ S, g.speed x ≤ K * g.val x * τ.speed x)
    (h : τ.val v ≤ τ.val u + C) :
    g.val v ≤ Real.exp (K * C) * g.val u := by
  have he : 1 ≤ Real.exp (K * C) := Real.one_le_exp (mul_nonneg hK hC)
  rcases le_total v u with hvu | huv
  · exact (g.mono hs hv hu hvu).trans (le_mul_of_one_le_left (g.pos hu).le he)
  have hsub := hs.ordConnected.out hu hv
  have hd : Real.log (g.val v) - Real.log (g.val u) ≤ K * (τ.val v - τ.val u) := by
    refine difference_le (f := fun x => Real.log (g.val x)) (f' := fun x => g.speed x / g.val x)
      huv (fun x hx => (g.first x (hsub hx)).log (g.pos (hsub hx)).ne')
      (fun x hx => τ.first x (hsub hx)) ?_
    exact fun x hx => (div_le_iff₀ (g.pos (hsub hx))).mpr (by
      rw [mul_right_comm]; exact hadj x (hsub hx))
  rw [← Real.exp_log (g.pos hv), ← Real.exp_log (g.pos hu), ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h hK]

end Hilbert16.Defects

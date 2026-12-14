module

public import Hilbert16.Defects.Bounds
public import Hilbert16.Defects.Target

@[expose] public section

/-! Secondary cosines (§5.11) and the inverse rates of junction defects (§5.16). -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

/-- At a point u + it, τ is the current log-scale, g the adjacent gap and
η the cosine of the current phase. One may take x to be the positive part
of the uncorrected side coordinate. -/
structure Point (S : Set ℝ) (K : ℝ) where
  convex : Convex ℝ S
  τ : Rate S
  g : Rate S
  adj : ∀ x ∈ S, g.speed x ≤ K * g.val x * τ.speed x
  const : 2 ≤ K
  u : ℝ
  hu : u ∈ S
  t : ℝ
  η : ℝ
  cos_pos : 0 < η
  cos_le : η ≤ 1
  x : ℝ
  nonneg : 0 ≤ x
  upper : x ≤ K * Real.exp (τ.val u) * η
  width : |t| * τ.val u ≤ K

namespace Point

variable {S : Set ℝ} {K : ℝ} (A : Point S K)

def T := A.τ.val A.u + A.g.val A.u
def V := Real.exp A.T / (A.τ.speed A.u + A.g.speed A.u)

lemma one_le_τ : 1 ≤ A.τ.val A.u := by linarith [A.τ.large A.u A.hu]
lemma τ_le_T : A.τ.val A.u ≤ A.T := le_add_of_nonneg_right (A.g.pos A.hu).le
lemma one_le_T : 1 ≤ A.T := A.one_le_τ.trans A.τ_le_T
include A in
lemma K_pos : 0 < K := by linarith [A.const]
lemma V_pos : 0 < A.V := div_pos (Real.exp_pos _) (add_pos (A.τ.speed_pos A.hu) (A.g.speed_pos A.hu))
lemma upper' : A.x ≤ K * Real.exp (A.τ.val A.u) :=
  A.upper.trans (mul_le_of_le_one_right (mul_nonneg A.K_pos.le (Real.exp_pos _).le) A.cos_le)

end Point

/-- β is the optional secondary cosine or the inverse junction rate. Δ and D
are zero or the value and speed of the earlier gap. -/
structure Secondary {S : Set ℝ} {K : ℝ} (A : Point S K) (N : ℕ) (F β : ℝ) : Prop where
  lower : A.T ≤ F
  loss : 1 ≤ K * β * F ^ N
  relative : ∃ Δ D : ℝ, 0 ≤ Δ ∧ A.T + Δ ≤ F ∧ D ≤ Δ ^ 2 ∧
    A.η ≤ K * β * (1 + A.g.speed A.u + D)

namespace Secondary

variable {S : Set ℝ} {K F β : ℝ} {A : Point S K} {N : ℕ}

lemma pos (H : Secondary A N F β) : 0 < β := by
  have h := A.one_le_T.trans H.lower
  exact pos_of_mul_pos_right
    (pos_of_mul_pos_left (zero_lt_one.trans_le H.loss) (by positivity)) A.K_pos.le

/-- No secondary index, or an index no earlier than the current one. -/
lemma outer (hF : A.T ≤ F) (hl : 1 ≤ K * β * F ^ N) (hb : A.η ≤ β) :
    Secondary A N F β := by
  refine ⟨hF, hl, 0, 0, le_rfl, by simpa, by norm_num, ?_⟩
  have hp := A.cos_pos.trans_le hb
  exact hb.trans ((le_mul_of_one_le_left hp.le (by linarith [A.const])).trans
    (le_mul_of_one_le_right (mul_nonneg A.K_pos.le hp.le) (by linarith [A.g.speed_pos A.hu])))

/-- The inner-band lower bound and the angular-difference bound in (5.11)
and (5.19). For a junction use β = 1/(μ + g′ + D). -/
lemma inner {Δ D k : ℝ} (hN : 2 ≤ N) (hk : 1 ≤ k) (hk' : k ^ 2 ≤ K)
    (hΔ : 0 ≤ Δ) (hF : A.T + Δ ≤ F) (hD : 0 ≤ D) (hD' : D ≤ Δ ^ 2)
    (hb : 1 ≤ k * β * (A.τ.speed A.u + A.g.speed A.u + D))
    (hη : A.η ≤ β + k * (A.g.speed A.u + D) / (A.τ.speed A.u + A.g.speed A.u + D)) :
    Secondary A N F β := by
  let μ := A.τ.speed A.u
  let p := A.g.speed A.u
  have hμ : 0 < μ := A.τ.speed_pos A.hu
  have hp : 0 < p := A.g.speed_pos A.hu
  have hden : 0 < μ + p + D := by positivity
  have hβ : 0 < β := pos_of_mul_pos_right (pos_of_mul_pos_left
    (zero_lt_one.trans_le hb) hden.le) (by linarith)
  have hlo : A.T ≤ F := by linarith
  have hτ := A.τ.pos A.hu
  have hg := A.g.pos A.hu
  have hsq : μ + p + D ≤ (A.T + Δ) ^ 2 := by
    unfold Point.T
    dsimp only [μ, p]
    nlinarith [A.τ.upper_sq A.hu, A.g.upper_sq A.hu,
      mul_nonneg (add_pos hτ hg).le hΔ, mul_pos hτ hg]
  have hn : μ + p + D ≤ F ^ N := calc
    _ ≤ (A.T + Δ) ^ 2 := hsq
    _ ≤ F ^ 2 := by have := A.one_le_T; gcongr
    _ ≤ F ^ N := pow_le_pow_right₀ (A.one_le_T.trans hlo) hN
  have hkK : k ≤ K := by nlinarith
  have hK := A.K_pos
  refine ⟨hlo, hb.trans (by gcongr), Δ, D, hΔ, hF, hD', hη.trans ?_⟩
  have hi : 1 / (μ + p + D) ≤ k * β := (div_le_iff₀ hden).mpr hb
  have hh : k * (p + D) / (μ + p + D) ≤ K * β * (p + D) := calc
    _ = k * (p + D) * (1 / (μ + p + D)) := by ring
    _ ≤ k * (p + D) * (k * β) := by gcongr
    _ = k ^ 2 * β * (p + D) := by ring
    _ ≤ _ := by gcongr
  change β + k * (p + D) / (μ + p + D) ≤ K * β * (1 + p + D)
  linarith [le_mul_of_one_le_left hβ.le (hk.trans hkK)]

/-- Absorption of the earlier gap, Lemma 5.7. -/
lemma angular (H : Secondary A N F β) :
    A.η ≤ 18 * K * β * A.g.speed A.u * Real.exp (F - A.T) := by
  obtain ⟨Δ, D, hΔ, hF, hD, he⟩ := H.relative
  let p := A.g.speed A.u
  have hp : 1 ≤ p := A.g.fast A.hu
  have hx : 1 ≤ Real.exp (F - A.T) := Real.one_le_exp (sub_nonneg.mpr H.lower)
  have h := (square_exp hΔ).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show Δ / 2 ≤ F - A.T by linarith)) (by norm_num))
  have hh : 1 + p + D ≤ 18 * p * Real.exp (F - A.T) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx)]
  refine he.trans ((mul_le_mul_of_nonneg_left hh (mul_pos A.K_pos H.pos).le).trans_eq ?_)
  unfold p
  ring

lemma log_loss (H : Secondary A N F β) :
    -(Real.log K + (N : ℝ) * Real.log F) ≤ Real.log β := by
  have hK := A.K_pos
  have hβ := H.pos
  have hF := A.one_le_T.trans H.lower
  have h := Real.log_nonneg H.loss
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hK.ne' hβ.ne', Real.log_pow] at h
  linarith

end Secondary
end Hilbert16.Defects

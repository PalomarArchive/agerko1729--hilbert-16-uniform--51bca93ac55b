module

public import Hilbert16.Defects.Track

@[expose] public section

/-! The two forms of defect weight. -/

noncomputable section

namespace Hilbert16.Defects.Site

open Set Filter Topology Flags Flags.Layout

variable {S : Set ℝ} {M K : ℝ} {n N : ℕ} {F : Fin (n+1) → ℝ → ℝ}
  {i j k l r s : Fin (n+1)} {E : Track S M F i} (Q : Site E j K)

lemma ge_next {k : Fin (n+1)} (hk : prev i < k) : i ≤ k :=
  le_of_not_gt fun h => hk.not_ge (le_prev h)

lemma earlier (hN : 2 ≤ N) (hk : i ≤ k) (hr : k ≤ r) {β : ℝ}
    (hβ : 1 ≤ K * β * Q.D k)
    (hη : Q.η (prev i) ≤ K * β * (1 + (Q.D k - Q.D (prev i)))) :
    Secondary Q.point N (Q.X r) β := by
  have hp : 0 ≤ K * β := (pos_of_mul_pos_left (zero_lt_one.trans_le hβ) (Q.D_pos k).le).le
  have hD : Q.D k ≤ Q.X r ^ N := (Q.D_upper k).trans ((pow_le_pow_left₀ (Q.X_pos k).le
    (Q.X_le hr) 2).trans (pow_le_pow_right₀ (Q.X_one r) hN))
  refine ⟨Q.top.trans_le (Q.X_le (hk.trans hr)), hβ.trans (mul_le_mul_of_nonneg_left hD hp),
    Q.X k - Q.X i, Q.D k - Q.D i, sub_nonneg.mpr (Q.X_le hk), ?_, (E.sub_rate hk Q.hu).2, ?_⟩
  · rw [Q.top]
    linarith [Q.X_le hr]
  rw [Q.speed]
  convert hη using 1 <;> first | rfl | ring

/-- The collar condition on a junction only needs an upper bound for
the cosine times the junction rate. -/
lemma junction (hN : 2 ≤ N) (hj : i ≤ j) (hc : 8 * (1 + Q.D j * Q.η j) ≤ K) :
    ∃ H : Weight Q.point N, H.Valid M ∧ H.R = Q.X j ∧ H.U = Real.exp (Q.X j) / Q.D j := by
  have hp := Q.D_pos j
  have h₁ := (Q.phases j le_rfl _ ((prev_lt E.nz).trans_le hj)).upper
  change Q.D j * Q.η (prev i) ≤ 8 * (Q.D j * Q.η j + (Q.D j - Q.D (prev i))) at h₁
  have hh : 8 ≤ K := by linarith [mul_nonneg hp.le (Q.η_nonneg le_rfl)]
  have h₂ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (Q.D_le Q.current))
  have h : Secondary Q.point N (Q.X j) (1 / Q.D j) := by
    apply Q.earlier hN hj le_rfl <;> field_simp <;> linarith
  refine ⟨⟨Q.X j,Q.X j,1 / Q.D j,h⟩, .inl rfl,rfl,?_⟩
  unfold Weight.U
  ring

/-- A band has a common polynomial buffer at its current index. Inner
indices additionally have an inverse-rate margin. -/
structure Buffer (Q : Site E j K) (N : ℕ) : Prop where
  order : 2 ≤ N
  outer : 1 ≤ K * Q.η (prev i) * Q.X (prev i) ^ N
  inner : ∀ k, i ≤ k → k ≤ j → 8 ≤ K * Q.η k * Q.D k
  const : 8 ≤ K

namespace Buffer

variable {Q} (b : Q.Buffer N)
include b

lemma outer_scale (hr : i ≤ r) {β : ℝ} (ha : Q.η (prev i) ≤ β) :
    Secondary Q.point N (Q.X r) β := by
  have hK := Q.point.K_pos
  have hp : 0 ≤ β := Q.angle.le.trans ha
  have hx := Q.X_pos (prev i)
  refine Secondary.outer (Q.top.trans_le (Q.X_le hr)) (b.outer.trans ?_) ha
  gcongr
  exact Q.X_le ((prev_lt E.nz).le.trans hr)

lemma scale (hk : k ≤ j) (hr : i ≤ r) (hr' : k ≤ r) :
    Secondary Q.point N (Q.X r) (Q.η k) := by
  rcases le_or_gt k (prev i) with h | h
  · exact b.outer_scale hr (Q.η_mono h Q.current)
  have hi := ge_next h
  have hβ := b.inner k hi hk
  apply Q.earlier b.order hi hr' (by linarith)
  have h₁ := (Q.phases k hk _ h).upper
  change Q.D k * Q.η (prev i) ≤ 8 * (Q.D k * Q.η k + (Q.D k - Q.D (prev i))) at h₁
  apply le_of_mul_le_mul_left _ (Q.D_pos k)
  linarith only [h₁, mul_le_mul_of_nonneg_right b.const (mul_nonneg (Q.D_pos k).le (Q.η_nonneg hk)),
    mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr (Q.D_le h.le))]

lemma leading (hs : s ≤ j) : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ q ≤ 16 * Q.η s ∧
    Leading Q.point N (E.log s) q := by
  rcases lt_trichotomy (prev i) s with h | rfl | h
  · have hi := ge_next h
    have ht := b.scale hs hi le_rfl
    exact ⟨Q.η s,ht.pos,Q.η_le _,by linarith [ht.pos],.early ht.lower ht.loss⟩
  · have ht : 0 < Q.η (prev i) := Q.angle
    exact ⟨_, ht,Q.η_le _, by linarith,.equal rfl le_rfl b.outer⟩
  let q := max (Q.η (prev i)) ((Q.D (prev i) - Q.D s) / Q.D (prev i))
  have hp := Q.D_pos (prev i)
  have ht : 0 < Q.η (prev i) := Q.angle
  have hq : q ≤ 1 := max_le (Q.η_le _) ((div_le_one hp).mpr (sub_le_self _ (Q.D_pos s).le))
  have hc := (Q.phases (prev i) Q.current _ h).lower
  change Q.D (prev i) * Q.η (prev i) + (Q.D (prev i) - Q.D s) ≤ 16 * Q.D (prev i) * Q.η s at hc
  have ha : q ≤ 16 * Q.η s := max_le (by linarith [Q.η_mono h.le Q.current])
    ((div_le_iff₀ hp).mpr (by linarith [mul_pos hp ht]))
  refine ⟨q,ht.trans_le (le_max_left _ _),hq,ha,.later (E.between h) ?_ ?_ (le_max_left _ _) ?_⟩
  · intro v _
    change F (prev i) v = F s v + (F (prev i) v - F s v)
    ring
  · change Q.D (prev i) = Q.D s + (E.between h).speed Q.u
    rw [E.diff_speed h Q.hu]
    unfold D
    ring
  change (E.between h).speed Q.u ≤ q * Q.D (prev i)
  rw [E.diff_speed h Q.hu]
  exact (div_le_iff₀ hp).mp (le_max_right _ _)

end Buffer

/-- The weight of a cutoff divides out the secondary phase only when
there is a secondary index. -/
def secondary (z : Fin (n+1) → ℂ) (k : Option (Fin (n+1))) :=
  k.elim 1 (fun l => Real.cos (z l).im)

/-- Real and complex estimates for a dependent scale with leading index s. -/
structure Dominant (Q : Site E j K) (r s : Fin (n+1)) : Prop where
  order : j < r
  lead : s ≤ j
  upper : ∀ v ∈ S, F r v ≤ M * Real.exp (F s v)
  lower : Real.exp (Q.X s) ≤ M * Q.X r
  real : 16 * Q.η s * Real.exp (Q.X s) ≤ M * (Q.z r).re
  taylor : Q.X r - (Q.z r).re ≤ Q.X r ^ (9/8:ℝ) * Q.t ^ 2

lemma cutoff (b : Q.Buffer N) (h : Q.Dominant r s)
    (k : Option (Fin (n+1))) (hk : ∀ l ∈ k, l ≤ j) :
    ∃ H : Weight Q.point N, H.Valid M ∧ H.R = (Q.z r).re ∧
      H.U = Real.exp (Q.z r).re * secondary Q.z k := by
  have hi := ge_next (Q.current.trans_lt h.order)
  have hb : Secondary Q.point N (Q.X r) (secondary Q.z k) := by
    cases k with
    | none => exact b.outer_scale hi (Q.η_le _)
    | some k =>
      have he := hk k (by simp)
      exact b.scale he hi (he.trans h.order.le)
  let H : Weight Q.point N := ⟨Q.X r, (Q.z r).re, secondary Q.z k, hb⟩
  obtain ⟨q,hq,hq',ha,hl⟩ := b.leading h.lead
  have hh := (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans h.real
  have hp : 0 < (Q.z r).re := pos_of_mul_pos_right
    ((mul_pos hq (Real.exp_pos _)).trans_le hh) (by linarith [E.fixed])
  refine ⟨H, .inr ⟨⟨E.log s, q, hq, hq', hl, ?_, ?_, ?_, ?_, fun _ => hh, .inr ?_⟩⟩, rfl, rfl⟩
  · exact (h.upper Q.u Q.hu).trans (mul_le_mul_of_nonneg_right Q.const (Real.exp_pos _).le)
  · exact h.lower.trans (mul_le_mul_of_nonneg_right Q.const (Q.X_pos r).le)
  · intro v hv
    exact ((sub_le_self (F i v) ((E.log (prev i)).pos hv).le).trans (E.le hi hv)).trans (h.upper v hv)
  · exact hh.trans (mul_le_mul_of_nonneg_right Q.const hp.le)
  · exact h.taylor.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (Real.rpow_nonneg (Q.X_pos r).le _) (by linarith [b.const])) (sq_nonneg _))

end Hilbert16.Defects.Site


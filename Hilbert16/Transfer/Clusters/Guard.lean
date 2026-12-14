module

public import Hilbert16.Transfer.Clusters.Zone

@[expose] public section

/-! At each fixed cutoff the finitely many small denominators
stay nonzero on a common disc. Every other deletion has cost
at most a constant divided by the number of remaining gaps. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
namespace Rates
variable {A : ℝ} (R : Rates A)

lemma gap (hl : R.Legal l) (p : Pivot l) (hc : R.K*‖c‖ ≤ 1/4)
    (hp : 8*p.low.1 ≤ p.high.1) : A*((p.tail.length:ℝ)+1) ≤ ‖p.den c‖ := by
  have hi := hl.mem _ p.high_mem
  have hj := hl.mem _ p.low_mem
  have ht := (R.limits hi hc).1
  change _ ≤ (value p.high c).re at ht
  have h' := (le_abs_self _).trans (Complex.abs_re_le_norm (value p.high c))
  unfold Pivot.den
  linarith [hl.high p,(R.limits hj hc).2,norm_sub_norm_le (value p.high c) (value p.low c),R.nonneg hj]

lemma finite_gaps (H D : ℝ) : ∃ B ≥ (1:ℝ), ∀ᶠ c in 𝓝 (0:ℂ),
    ∀ a ∈ R.S, ∀ b ∈ R.S, a.1 < b.1 → b.1 ≤ H → D ≤ ‖value b c-value a c‖*B := by
  let S := {a ∈ R.S | a.1 ≤ H}
  have hs := R.finite H
  have ht : ∀ᶠ B : ℝ in atTop, ∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → D < ‖value b 0-value a 0‖*B := by
    apply hs.eventually_all.mpr
    intro a _
    apply hs.eventually_all.mpr
    intro b _
    by_cases h : a.1 < b.1
    · have hi : 0 < ‖value b 0-value a 0‖ := by
        simp only [value,mul_zero,add_zero,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h.le)]
        linarith
      exact ((tendsto_id.const_mul_atTop hi).eventually_gt_atTop D).mono fun _ h _ => h
    exact .of_forall (fun _ hp => (h hp).elim)
  obtain ⟨B,hB,ht⟩ := ((eventually_ge_atTop 1).and ht).exists
  have he : ∀ᶠ c in 𝓝 (0:ℂ), ∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → D ≤ ‖value b c-value a c‖*B := by
    refine hs.eventually_all.mpr fun a ha => hs.eventually_all.mpr fun b hb => ?_
    by_cases h : a.1 < b.1
    · have hc := ((analytic_value b 0).sub (analytic_value a 0)).continuousAt.norm.mul_const B
      exact (continuousAt_const.eventually_lt hc (ht a ha b hb h)).mono fun _ h _ => h.le
    exact .of_forall (fun _ hp => (h hp).elim)
  exact ⟨B,hB,he.mono (fun _ h _ ha _ hb hl hm => h _ ⟨ha,hl.le.trans hm⟩ _ ⟨hb,hm⟩ hl)⟩

structure Guard (H : ℝ) where
  radius : ℝ
  pos : 0 < radius
  bonus : ℝ
  large : 1 ≤ bonus
  N : ℕ
  safe : ∀ {c l}, ‖c‖ < radius → R.Legal l → ∀ p : Pivot l, p.low.1 ≤ H →
    2*((p.tail.length:ℝ)+1) ≤ ‖p.den c‖ * margin A * (if p.tail.length < N then bonus else 1)

theorem guard (H : ℝ) : Nonempty (R.Guard H) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (8*H/(2*A))
  obtain ⟨B,hB,hs⟩ := R.finite_gaps (8*H) (2*N)
  have hA := R.pos
  have hc : ∀ᶠ c in 𝓝 (0:ℂ), R.K*‖c‖ < 1/4 :=
    (continuousAt_const.mul continuous_norm.continuousAt).eventually_lt continuousAt_const (by simp)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hc.and hs)
  refine ⟨⟨r,hr,B,hB,N,?_⟩⟩
  intro c l hc hl p hv
  obtain ⟨hc,hs⟩ := h (y := c) (by simpa using hc)
  by_cases ht : p.high.1 ≤ 8*H
  · have he := hs _ (hl.mem _ p.low_mem) _ (hl.mem _ p.high_mem) p.lt ht
    have hi : ((p.tail.length:ℝ)+1) < N :=
      lt_of_le_of_lt ((le_div_iff₀ (by positivity)).mpr (by linarith [hl.high p])) hN
    rw [ite_eq_left (by exact_mod_cast (by linarith : (p.tail.length:ℝ) < N))]
    change 2*N ≤ ‖p.den c‖*B at he
    calc
      _ ≤ ‖p.den c‖*B := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) (margin_ge A)) (by linarith)
  have hi := R.gap hl p hc.le (by linarith)
  have hm : 2*((p.tail.length:ℝ)+1) ≤ ‖p.den c‖ * margin A := by
    calc
      _ ≤ (A*((p.tail.length:ℝ)+1))*(4/A) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul hi (le_max_right _ _) (by positivity) (norm_nonneg _)
  exact hm.trans (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (margin_pos _).le) (by split_ifs <;> linarith))

end Rates
end Hilbert16.Transfer.Cluster


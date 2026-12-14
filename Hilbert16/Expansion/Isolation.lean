module

public import Hilbert16.Expansion.Decay

@[expose] public section

/-!
# Isolation of a coefficient (Lemma 6.12)

First select a fixed small collar parameter, then go far out on
that collar. The earlier siblings have a rate independent of the
parameter. No such uniformity is required of the resulting error.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Expansion

variable {X : Type*}

structure Collars (X : Type*) where
  V : X → ℝ
  Z : X → ℂ
  points : ℝ → Filter X
  bounds : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ x in points ε,
    0 ≤ V x ∧ ε/3 * V x ≤ (Z x).re ∧ (Z x).re ≤ 3*ε * V x

namespace Collars

variable (K : Collars X) (S : X → ℂ) (T : ℝ → X → ℂ) (I : Finset ℝ)

def small (f : X → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] 0, Estimate (K.points ε) K.V f c

def remainder : X → ℂ := S - ∑ b ∈ I, weight K.Z (-b) * T b

def transition (M : ℝ) : Prop :=
  (∀ᶠ ε in 𝓝[>] 0, Estimate (K.points ε) (fun x => (K.Z x).re) (K.remainder S T I) M) ∧
  ∀ b ∈ I, ∀ᶠ ε in 𝓝[>] 0, Subexponential (K.points ε) K.V (T b)

def isolates (a : ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] 0, Decays (K.points ε) K.V (weight K.Z a * S - T a)

variable {K S T I} {a b M : ℝ}

theorem earlier (h : K.small (T b)) (hb : b < a) :
    ∀ᶠ ε in 𝓝[>] 0, Decays (K.points ε) K.V (weight K.Z (a-b) * T b) := by
  obtain ⟨c,hc,h⟩ := h
  have hl : ∀ᶠ ε : ℝ in 𝓝[>] 0, (a-b)*(3*ε) < c/2 :=
    ((show ContinuousAt (fun ε : ℝ => (a-b)*(3*ε)) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos hc)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hl,h,K.bounds] with ε hε he hv
  have hw : Estimate (K.points ε) K.V (weight K.Z (a-b)) (-(c/2)) := by
    apply weight_bound
    filter_upwards [hv] with x hx
    rw [neg_neg]
    calc
      _ ≤ (a-b) * (3*ε * K.V x) := mul_le_mul_of_nonneg_left hx.2.2 (sub_nonneg.mpr hb.le)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hε.le hx.1
  exact ⟨_,by linarith,hw.mul he⟩

theorem later (h : ∀ᶠ ε in 𝓝[>] 0, Subexponential (K.points ε) K.V (T b)) (hb : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, Decays (K.points ε) K.V (weight K.Z (a-b) * T b) := by
  filter_upwards [self_mem_nhdsWithin,h,K.bounds] with ε hε he hv
  have hw : Decays (K.points ε) K.V (weight K.Z (a-b)) := by
    refine ⟨(b-a)*(ε/3),mul_pos (sub_pos.mpr hb) (div_pos hε (by norm_num)),weight_bound ?_⟩
    filter_upwards [hv] with x hx
    have := mul_le_mul_of_nonpos_left hx.2.1 (sub_nonpos.mpr hb.le)
    linarith
  exact hw.mul_subexponential he

theorem weighted_remainder (h : K.transition S T I M) (ha : a < M) :
    ∀ᶠ ε in 𝓝[>] 0, Decays (K.points ε) K.V (weight K.Z a * K.remainder S T I) := by
  filter_upwards [self_mem_nhdsWithin,h.1,K.bounds] with ε hε he hv
  obtain ⟨B,hB⟩ := he
  refine ⟨(M-a)*(ε/3),mul_pos (sub_pos.mpr ha) (div_pos hε (by norm_num)),B,?_⟩
  filter_upwards [hB,hv] with x he' hx
  rw [Pi.mul_apply,norm_mul,norm_weight]
  apply le_trans (mul_le_mul_of_nonneg_left he' (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left hx.2.1 (sub_nonneg.mpr ha.le)
  linarith

theorem decompose (ha : a ∈ I) : weight K.Z a * S - T a =
    weight K.Z a * K.remainder S T I + ∑ b ∈ I.erase a, weight K.Z (a-b) * T b := by
  unfold remainder
  rw [mul_sub,Finset.mul_sum]
  simp_rw [← mul_assoc,weight_mul,← sub_eq_add_neg]
  rw [← Finset.sum_erase_add _ _ ha,sub_self]
  have h : weight K.Z 0 = 1 := by ext x; simp [weight]
  rw [h,one_mul]
  abel

/-- The earlier rate is fixed before shrinking the collar. Its
threshold and the prefactor may still depend on the chosen collar. -/
theorem isolate (h : K.transition S T I M) (ha : a ∈ I) (hM : a < M)
    (he : ∀ b ∈ I, b < a → K.small (T b)) : K.isolates S T a := by
  have hb : ∀ᶠ ε in 𝓝[>] 0, ∀ b ∈ I.erase a,
      Decays (K.points ε) K.V (weight K.Z (a-b) * T b) := by
    refine (eventually_all_finset _).mpr fun b hb => ?_
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hb
    rcases lt_or_gt_of_ne hne with hba | hab
    · exact earlier (he _ hi hba) hba
    · exact later (h.2 _ hi) hab
  unfold isolates
  rw [decompose ha]
  filter_upwards [weighted_remainder h hM,hb,K.bounds] with ε h₁ h₂ h₃
  have hv := h₃.mono fun _ hx => hx.1
  exact h₁.add (Decays.sum h₂ hv) hv

end Collars
end Hilbert16.Expansion

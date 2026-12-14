module

public import Hilbert16.Insertion.WidthRoot
public import Hilbert16.Insertion.DampedJets

@[expose] public section

/-! # Ordinary bounds by a negligible ordered monomial -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {D : Chart} {L : HitFloor} {f g h : D.Scalar} {k : ℕ}

def Suppressed (D : Chart) (L : HitFloor) (f : D.Scalar) :=
  f =ᶠ[D.box.nearby] 0 ∨ ∃ a : Exponent D.n, 0 < a ∧ L.Negligible (D.values (D.W.monomial a)) ∧
    ∃ M ≥ (0:ℝ),∀ᶠ z in D.box.ranges, |f z| ≤ M * D.W.monomial a z

namespace Suppressed
variable {a : Exponent D.n}

theorem negligible_fraction (hm : L.Negligible (D.values (D.W.monomial a))) (hk : 0 < k) :
    L.Negligible (D.values (D.W.monomial (Scales.fraction a k))) := by
  intro m
  filter_upwards [L.pos,hm (m*k)] with i hi he
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg hi.le m) hk.ne').mp
  rw [← pow_mul,← norm_pow,show D.values (D.W.monomial (Scales.fraction a k)) i^k = D.values (D.W.monomial a) i from fraction_power D.W a hk _]
  exact he

lemma positive (hm : L.Negligible (D.values (D.W.monomial a))) : 0 < a := by
  by_contra! hn
  have hu := hm.zero.eventually_lt_const one_pos
  have hl : ∀ᶠ i in atTop, 1 ≤ D.values (D.W.monomial a) i := by
    rcases (le_of_not_gt hn).eq_or_lt with he|he
    · rw [he,D.W.one]; exact .of_forall fun _ => le_rfl
    exact ((D.W.large he D.box.b).comp D.box.hits).eventually_ge_atTop _
  obtain ⟨_,h₁,h₂⟩ := (hu.and hl).exists
  exact h₁.not_ge h₂

theorem first (H : D.W.First f) (hm : L.Negligible (D.values (D.W.monomial H.order))) : Suppressed D L f := by
  let M := |H.coeff D.box.b|+1
  refine .inr ⟨_,positive hm,hm,M,by unfold M; positivity,?_⟩
  filter_upwards [H.limit.self_of_nhds.abs.eventually_le_const (lt_add_one _)] with z hz
  rw [Scales.normalize,Pi.div_apply,abs_div,abs_of_pos (D.W.pos _ _),div_le_iff₀ (D.W.pos _ _)] at hz
  exact hz

theorem congr (hf : Suppressed D L f) (he : f =ᶠ[D.box.nearby] g) : Suppressed D L g := by
  rcases hf with h|⟨a,ha,hm,M,hM,hu⟩
  · exact .inl (he.symm.trans h)
  exact .inr ⟨a,ha,hm,M,hM,((he.filter_mono D.box.ranges_le_nearby).and hu).mono fun _ h => h.1 ▸ h.2⟩

theorem factor (hg : Suppressed D L g) {M : ℝ} (hf : ∀ᶠ z in D.box.ranges,|f z| ≤ M) :
    Suppressed D L (f*g) := by
  rcases hg with h|⟨a,ha,hm,C,hc,hg⟩
  · exact .inl (h.mono fun _ h => by simp [h])
  refine .inr ⟨a,ha,hm,|M| * C,mul_nonneg (abs_nonneg _) hc,?_⟩
  filter_upwards [hf,hg] with z hu hv
  rw [Pi.mul_apply,abs_mul,mul_assoc]
  exact mul_le_mul (hu.trans (le_abs_self _)) hv (abs_nonneg _) (abs_nonneg _)

theorem root (hg : Suppressed D L g) (hk : 0 < k) (he : ∀ᶠ z in D.box.nearby, |f z|^k ≤ |g z|) :
    Suppressed D L f := by
  rcases hg with h|⟨a,ha,hm,M,hM,hu⟩
  · left
    filter_upwards [h,he] with z hz hu
    by_contra hn
    have ht := pow_pos (abs_pos.mpr (show f z ≠ 0 from hn)) k
    rw [hz,Pi.zero_apply,abs_zero] at hu; linarith
  let b := Scales.fraction a k
  refine .inr ⟨b,Scales.fraction_pos ha hk,negligible_fraction hm hk,M+1,by linarith,?_⟩
  filter_upwards [he.filter_mono D.box.ranges_le_nearby,hu] with z hz hu
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg (by linarith) (D.W.pos _ _).le) hk.ne').mp
  rw [mul_pow,show D.W.monomial b z ^ k = D.W.monomial a z from fraction_power D.W a hk z]
  exact (hz.trans hu).trans (mul_le_mul_of_nonneg_right
    ((lt_add_one M).le.trans (le_self_pow₀ (by linarith) hk.ne')) (D.W.pos _ _).le)

end Suppressed
end Hilbert16.Insertion

module

public import Hilbert16.Flags.Zone.Budget
public import Hilbert16.Flags.Freezing.Compensation

@[expose] public section

/-! A cutoff from a lower band pays for the junction scale
on the entire sector. The comparison splits at speed ratio eight. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Defects
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ} {d : Option ℝ}
  {i j : Fin (n+1)} {z : ℂ} {M K R X W : ℝ} (D : L.TestPath a b A B U p d)

def junctionFactor (K : ℝ) := max (factor K+1) (64 * collarFactor K 8 (1/64) 1)

lemma TestPath.cover_junction (hi : i ≠ 0) (hz : z ∈ D.sector i) (hK : 4 ≤ K) (hr : -R ≤ z.re)
    (H : L.CostBounds a b M K R (1/64) 1 8 1 0 i z X W) :
    L.junctionWeight a b i z.re ≤ junctionFactor K * W := by
  have hW := (Real.exp_pos _).le.trans H.envelope
  let T := D.along i hi
  have hh := hz.2.1
  by_cases h : L.rate a b i z.re ≤ 8 * L.rate a b (prev i) z.re
  · have ht : L.speedAt a b i z.re ≤ 8 * L.rate a b (prev i) z.re :=
      (sub_le_self _ (D.rate_pos (prev i) hz.1).le).trans h
    have hu := T.collar_size D.exponent hz
    have hv := (T.strip (prev i) z (T.nest (prev_lt hi).le hz)).upper p D.exponent
    have hm : L.collarSize a b i z.re ≤ L.reScale a b (prev i) z := hu.trans hv
    have hb := H.collar z.re hr ht (L.collarSize a b i z.re) le_rfl (by rwa [one_mul])
    have hp : 0 ≤ L.targetWeight a b i z.re := div_nonneg (Real.exp_pos _).le (zero_le_one.trans (T.speed_fast hz.1))
    have he := (mul_le_mul_of_nonneg_right hm hp).trans hb
    rw [mul_comm (L.collarSize ..),T.collar_weight hz.1] at he
    exact (show _ ≤ (64 * collarFactor K 8 (1/64) 1)*W by linarith).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hW)
  have he := mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg z.im)
  exact (H.tube (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)

variable (T : L.Moving m A B U p d) (ord : β × ℂ → Y)
theorem Moving.earlier_cutoff [m.NeBot] (hi : i ≠ 0) (k : ℕ) :
    ∃ C > 0, ∀ᶠ x in T.points k (T.sector i), ∀ j s, i ≤ j → L.dep j → L.child j < i → (∀ t ∈ s,t < i) →
      T.V i x ≤ C * compensated j s (T.point ord x) := by
  obtain ⟨K,hK,hk⟩ := T.request one_pos 4
  have hp : 0 < junctionFactor K := lt_of_lt_of_le (mul_pos (by norm_num) (collarFactor_pos ..)) (le_max_right _ _)
  have hc := T.compare hi ⟨one_pos,le_rfl⟩ hk (by norm_num : (0:ℝ)<1/64) one_pos (by norm_num : (0:ℝ) ≤ 8) one_pos (le_refl 0)
  refine ⟨junctionFactor K,hp,?_⟩
  filter_upwards [(T.anchor k _).eventually hc,T.here k (T.sector i)] with x hh hx j s hij hj hc hs
  let D := T.D x.1
  have ht := (T.stage_mono (Nat.zero_le k) _).trans hx.2
  have hz : x.2 ∈ D.sector i := hx.1
  have hu := (D.along i hi).collar_size D.exponent hz
  have ha : 0 ≤ L.collarSize (T.a x.1) (T.b x.1) i x.2.re :=
    div_nonneg (mul_nonneg (by positivity) (zero_le_one.trans ((D.along i hi).speed_fast hz.1))) (D.rate_pos _ hz.1).le
  have hd : D.Allowed (prev i) 1 x.2 (compensated j s (T.point ord x)) := by
    simp only [Moving.point,Moving.Z,TestPath.Z,compensated_eq]
    exact .cutoff _ j s le_rfl (D.sector_mono (prev_lt hi).le hz) hj ((prev_lt hi).trans_le hij)
      (le_prev hc) (fun t hv => le_prev (hs _ hv)) ⟨p,D.exponent,ha.trans hu⟩ (fun h => (lt_irrefl _ h).elim)
  obtain ⟨X,hX⟩ := hh _ ht _ hd
  exact D.cover_junction hi hz hK (by simpa only [neg_neg] using ht) hX

end Hilbert16.Flags.Layout

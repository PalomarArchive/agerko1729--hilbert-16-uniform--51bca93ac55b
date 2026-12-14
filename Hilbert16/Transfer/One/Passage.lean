module

public import Hilbert16.Transfer.One.Coefficient
public import Hilbert16.Realization.Moving.Budget

@[expose] public section

/-! The first one-rate transition. The analytic approximation
(9.50) is an input. The remainder on the good collars and the
incoming regularity of every extracted row are conclusions. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer
variable {r : Fin (n+1)} {M C ρ γ : ℝ} {c : Fin (n+1) → ℝ}
  {g : One.Columns (β × ℂ)} {E : ℕ → One.Cutoff ρ} {v u : ℕ}

def frequency (γ ρ : ℝ) (u : ℕ) : ℝ := u*γ*ρ

def frequencies (γ ρ : ℝ) (v : ℕ) : Finset ℝ :=
  (Finset.range (v+1)).image (frequency γ ρ)

lemma frequency_strict (hγ : 0 < γ) (hρ : 0 < ρ) : StrictMono (frequency γ ρ) :=
  fun _ _ h => mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hγ) hρ

lemma frequency_mem (hu : u ≤ v) : frequency γ ρ u ∈ frequencies γ ρ v :=
  Finset.mem_image.mpr ⟨u,Finset.mem_range.mpr (Nat.lt_succ_of_le hu),rfl⟩

lemma rim_le (i k) : T.points k (T.rim i) ≤ T.points k (T.zone (prev i)) :=
  T.points_le le_rfl ((T.here _ _).mono fun _ h => h.1.1)

structure OnePassage (c : Fin (n+1) → ℝ) (r : Fin (n+1)) (γ : ℝ) (G : β × ℂ → ℂ)
    (E : ℕ → One.Cutoff ρ) (g : One.Columns (β × ℂ)) (F : β × ℂ → ℂ) (M C : ℝ) : Prop where
  exponent : 0 < γ
  rate : 0 < ρ
  path : T.Intermediate c r (L.child r) M
  inputs : T.Ordinary G g E C (T.zone (L.child r)) 0
  approximation : One.Approximates (T.points 0 (T.zone r)) γ (T.action c r ρ G) g F

namespace OnePassage
variable {T} (H : T.OnePassage c r γ G E g F M C)
include H

lemma nonzero : r ≠ 0 := (Fin.zero_le _).trans_lt H.path.upper |>.ne'

lemma intermediate (hi : L.child r ≤ i) (hi' : i < r) : T.Intermediate c r i M :=
  ⟨H.path.pos,H.path.gap,H.path.holo,H.path.dep,H.path.support,hi,hi'⟩

variable [m.NeBot]

lemma ordinary (hi : L.child r ≤ i) : T.Ordinary G g E C (T.zone i) 0 :=
  H.inputs.restrict (T.zone_le hi 0)

lemma row_regular [l.NeBot] (hi : L.child r ≤ i) (hi' : i < r) (v : ℕ) :
    T.Regular i 0 (T.zone i) (T.bandRow c r i γ G E g v) :=
  (H.intermediate hi hi').regular_row H.rate (H.ordinary hi) v

lemma incoming [l.NeBot] (v : ℕ) : T.Regular (prev r) 0 (T.rim r) (T.bandRow c r (prev r) γ G E g v) :=
  (H.row_regular (le_prev H.path.upper) (prev_lt H.nonzero) v).restrict (T.rim_le r 0)

theorem extraction {d : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) (hd : d < frequency γ ρ (v+1)) :
    Expansion.Estimate (T.points 0 (T.collar r ε)) (T.re r)
      (F - ∑ u ∈ Finset.range (v+1), Expansion.weight (T.Z r) (-(frequency γ ρ u)) *
        T.bandRow c r (prev r) γ G E g u) d := by
  let Q := T.action c r ρ G
  have ht := T.collar_zone r 0 he
  have hp := (H.ordinary H.path.upper.le).restrict ht
  have hq := T.action_collar c H.rate he hp.bound
  have ha : One.Approximates (T.points 0 (T.collar r ε)) γ Q g F := by
    intro K
    obtain ⟨N,h⟩ := H.approximation K
    refine ⟨N,?_⟩
    filter_upwards [h] with a h
    obtain ⟨B,b,hb,h⟩ := h
    exact ⟨B,b,hb,h.filter_mono ht⟩
  have hd' : d < ((v:ℝ)+1)*γ*ρ := by simpa [frequency] using hd
  have hs := hq.extract H.exponent hp.coeff ha hd'
  have hu : ∀ x, Q x = (ρ:ℂ) * T.Z r x + (T.layer c (Finset.Iic (prev r)) + G) x := by
    intro x
    unfold Q action
    rw [iio_prev H.nonzero]
    rfl
  rw [One.rows_split hu] at hs
  exact hs

variable {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {w : List ℝ}

theorem budget [l.NeBot] (hv : u ≤ v) (hF : raw R w = F)
    (hc : ∀ k ≤ v, child R w (frequency γ ρ k) = T.bandRow c r (prev r) γ G E g k)
    (ha : ∀ k ≤ v, ∀ᶠ x in m, (R x).admissible (w ++ [frequency γ ρ k]))
    (hz : ∀ k < u, ZeroAt (m := m) R (w ++ [frequency γ ρ k])) :
    T.Budget R r w (frequency γ ρ u) (frequencies γ ρ v) := by
  have hs := frequency_strict H.exponent H.rate
  obtain ⟨d,hd,hd'⟩ := exists_between (hs (Nat.lt_succ_of_le hv))
  refine ⟨frequency_mem hv,⟨d,hd,?_⟩,?_,?_,fun h => (H.nonzero h).elim,fun h => (H.nonzero h).elim⟩
  · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 from one_pos)).filter_mono
      nhdsWithin_le_nhds] with ε h₁ h₂
    unfold Expansion.Collars.remainder
    rw [hF,frequencies,Finset.sum_image hs.injective.injOn]
    have h : (∑ k ∈ Finset.range (v+1), Expansion.weight ((T.collars r 0).Z) (-(frequency γ ρ k)) *
        child R w (frequency γ ρ k)) =
        ∑ k ∈ Finset.range (v+1), Expansion.weight (T.Z r) (-(frequency γ ρ k)) *
          T.bandRow c r (prev r) γ G E g k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      rfl
    rw [h]
    exact H.extraction ⟨h₁,h₂.le⟩ hd'
  · intro _ s hs
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
    have hk := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact ⟨ha _ hk,by rw [hc _ hk]; exact T.patchable H.nonzero (H.incoming k)⟩
  intro _ s h h'
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
  exact hz k (hs.lt_iff_lt.mp h')

end OnePassage
end Hilbert16.Flags.Layout.Moving

module

public import Hilbert16.Flags.Drifting.Strip
public import Hilbert16.Flags.Drifting.Profile
public import Hilbert16.Realization.Test
public import Hilbert16.Defects.Forward

@[expose] public section

/-! A junction or a surviving cutoff in a higher test absorbs
any fixed polynomial in the current real scale. This leaves a
uniform amount of damping for the adjusted path. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open CauchyGreen

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {v z : ℂ} {A B U p q r : ℝ}

def DriftDecay (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (A B U q r : ℝ) : Prop :=
  ∀ i z,L.FirstSector a b B 2 i z → 0 ≤ (L.sideFn a b i A q z).re → ∀ j ≤ i,L.dep j →
    L.Damped a b A B U r i z (jetNorm (dbar (b j)) z : ℂ)

lemma DriftDecay.base (h : L.DriftDecay a b A B U q r)
    (hz : L.FirstSector a b B 2 i z) (hq : 0 ≤ (L.sideFn a b i A q z).re) :
    L.Damped a b A B U r i z (L.baseJet b i z : ℂ) := by
  unfold baseJet
  rcases L.biggest_cases i (fun j => jetNorm (dbar (b j)) z) with he|⟨j,hj,hd,he⟩
  · rw [he,Complex.ofReal_zero]; exact .zero
  rw [he]; exact h i z hz hq j hj hd

lemma Damped.backstep {B' : ℝ} (h : L.Damped a b A B U r i z v) (hz : -B' ≤ z.re) :
    L.Damped a b A B' U r i z v := by
  cases h with
  | zero => exact .zero
  | junction k hk hs hc hb => exact .junction k hk ⟨hz,hs.2⟩ hc hb
  | cutoff k j s hk hs hd ho hl hm ha hn hb => exact .cutoff k j s hk ⟨hz,hs.2⟩ hd ho hl hm ha hn hb

def DefectReserve (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (A B U r J : ℝ) (i : Fin (n+1)) : Prop :=
  ∀ z,L.FirstSector a b B 2 i z → ∀ v,L.Damped a b A B U r i z v →
    ∀ w, ‖w‖ ≤ Real.exp (J*L.realPath a b i z.re)*‖v‖ →
      L.Damped a b A B U (r/2) i z w ∧ ‖w‖ ≤ Real.exp (-(J*L.realPath a b i z.re))

private lemma reserve_zero {w : ℂ} {t : ℝ} (he : ‖w‖ ≤ Real.exp t * ‖(0:ℂ)‖) :
    L.Damped a b A B U (r/2) i z w ∧ ‖w‖ ≤ Real.exp (-t) := by
  have hh : w = 0 := by simpa using he
  subst w
  exact ⟨.zero,by simp only [norm_zero]; positivity⟩

private lemma absorb {w : ℂ} {t W : ℝ} (hw : t ≤ (r/2)*W) (hv : ‖v‖ ≤ Real.exp (-r*W))
    (he : ‖w‖ ≤ Real.exp t*‖v‖) : ‖w‖ ≤ Real.exp (-(r/2)*W) ∧ ‖w‖ ≤ Real.exp (-t) := by
  have hh := he.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)
  rw [← Real.exp_add] at hh
  exact ⟨hh.trans (Real.exp_le_exp.mpr (by linarith)),hh.trans (Real.exp_le_exp.mpr (by linarith))⟩

lemma Comparisons.reserve {M K J : ℝ} (hj : j ≠ 0) (hr : 0 < r) (hJ : 0 ≤ J)
    (h : L.Comparisons a b M K A B 2 U r 1 1 1 0 (r/2) J j) :
    L.DefectReserve a b A B U r J (prev j) := by
  intro z hz v hv w he
  have hu : 0 ≤ L.reScale a b (prev j) z := by
    rw [reScale,Complex.exp_re]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hz.2.2))
  have hd (k) (hk : prev j ≤ k) (hs : L.FirstSector a b B 2 k z) (X W)
      (hd : L.DefectForm a b A U r 1 j k z X W) : J*L.realPath a b (prev j) z.re ≤ (r/2)*W :=
    (mul_le_mul_of_nonneg_left (by linarith) hJ).trans (h k hk z hs X W hd).growth
  cases hv with
  | zero => exact reserve_zero he
  | junction k hk hs hc hb =>
    have ht := hd _ hk.le hs _ _ (.junction (le_of_not_gt fun hj => hk.not_ge (le_prev hj)) hc)
    obtain ⟨hm,hh⟩ := absorb ht hb he
    exact ⟨.junction k hk hs hc hm,hh⟩
  | cutoff k j' s hk hs hd' ho hl hm ha hn hb =>
    have ht := hd _ hk hs _ _ (.cutoff j' s hd' ho hl hm ha (fun h => hn ((prev_lt hj).trans_le h)))
    obtain ⟨hv,hh⟩ := absorb ht hb he
    exact ⟨.cutoff k j' s hk hs hd' ho hl hm ha (fun h => (half_le_self hr.le).trans (hn h)) hv,hh⟩

theorem Fixed.drift_reserve [l.NeBot] {M W Y J : ℝ} (H : L.Fixed M)
    (hA : M ≤ A) (hU : 2 ≤ U) (hW : 2 ≤ W) (hr : 0 < r) (hJ : 0 ≤ J) (i : Fin (n+1)) :
    ∀ᶠ a in l,∀ b,L.Drifting a b B W Y → L.DefectReserve a b A B U r J i := by
  by_cases hi : i = Fin.last n
  · subst i
    refine Eventually.of_forall fun _ _ _ _ _ _ hv _ he => ?_
    cases hv with
    | zero => exact reserve_zero he
    | junction k hk => exact (hk.not_ge (Fin.le_last _)).elim
    | cutoff k j s hk _ _ hj => exact ((hk.trans_lt hj).not_ge (Fin.le_last _)).elim
  obtain ⟨j,hj,rfl⟩ : ∃ j ≠ 0,prev j = i := by
    have ht := lt_of_le_of_ne (Fin.le_last i) hi
    change i.val < n at ht
    exact ⟨⟨i.val+1,by omega⟩,by simp,Fin.ext (by simp [prev])⟩
  obtain ⟨K,N,hK⟩ := exists_request M 2 U r 1 hU hr
  obtain ⟨T,_,hT⟩ := hK.comparisons (L := L) (A := A) H.pos one_pos one_pos (le_refl 0) (half_pos hr) hJ
  filter_upwards [H.drift_along (B := B) (Y := Y) (T := T) hj hW hA hK.polynomial hr] with a ha b hb
  exact (hT (ha b hb)).reserve hj hr hJ

end Hilbert16.Flags.Layout

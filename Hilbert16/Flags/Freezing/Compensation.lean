module

public import Hilbert16.Flags.FrozenAt
public import Hilbert16.Flags.ActiveBand

@[expose] public section

/-! Scale cutoff weights absorb all fixed exponential growth on
the buffered zone where the frozen jets are compared. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (i : Fin (n+1)) (z : Point n Y) (r C : ℝ)

structure Compensation : Prop where
  nonneg : 0 ≤ (z.1 i).re
  dominates : ∀ j s,L.dep j → i < j → L.child j ≤ i → (∀ k ∈ s,k ≤ i) →
    0 < compensated j s z ∧ C*(1+(z.1 i).re) ≤ r*compensated j s z

variable {L i z r C} {t v w : ℝ}

lemma Compensation.absorb (h : L.Compensation i z (r/2) C) (hd : L.JetDamped i z r v)
    (hw : 0 ≤ w) (he : w ≤ Real.exp (C*(1+(z.1 i).re))*v) : L.JetDamped i z (r/2) w := by
  cases hd with
  | zero =>
    rw [mul_zero] at he
    rw [le_antisymm he hw]
    exact .zero
  | cutoff j s hj ho hl hs hb =>
    refine .cutoff j s hj ho hl hs (he.trans ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_))
    rw [← Real.exp_add,Real.exp_le_exp]
    have hh := (h.dominates j s hj ho hl hs).2
    linarith

lemma Compensation.reduce (h : L.Compensation i z t C) (hd : L.JetDamped i z r v)
    {r' : ℝ} (hr : r' ≤ r) (hw : 0 ≤ w) (he : w ≤ v) : L.JetDamped i z r' w := by
  cases hd with
  | zero => rw [le_antisymm he hw]; exact .zero
  | cutoff j s hj ho hl hs hb =>
    exact .cutoff j s hj ho hl hs (he.trans (hb.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hr) (h.dominates j s hj ho hl hs).1.le))))

lemma Compensation.unit (h : L.Compensation i z t C) (hd : L.JetDamped i z r v)
    (hr : 0 ≤ r) : v ≤ 1 := by
  cases hd with
  | zero => exact zero_le_one
  | cutoff j s hj ho hl hs hb =>
    exact hb.trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (h.dominates j s hj ho hl hs).1.le))

lemma compensated_eq (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (u : ℂ) (y : Y) j s :
    compensated j s (fun k => Complex.exp (L.path a b k u),y) = L.cutoffWeight a b j s u := by
  cases s <;> simp [compensated,cutoffWeight,Defects.Site.secondary,Complex.norm_exp,Complex.exp_re]

variable {A B U p : ℝ}

lemma TargetFamily.damped (P : L.TargetFamily m B (Y := Y)) {x : β} {w : ℂ}
    (hz : P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i)
    (hp : p ∈ Icc 2 U) (h : L.JetDamped i (P.point x) r v) (hw : ‖w‖ ≤ v) :
    L.Damped (P.anchor x) (P.background x) A B U r i (P.place x) w := by
  cases h with
  | zero =>
    rw [norm_eq_zero.mp (le_antisymm hw (norm_nonneg _))]
    exact .zero
  | cutoff j s hj ho hl hs hb =>
    rw [TargetFamily.point,compensated_eq] at hb
    exact .cutoff i j s le_rfl hz.1 hj ho hl hs ⟨p,hp,hz.2⟩ (fun h => (lt_irrefl _ h).elim) (hw.trans hb)

lemma Moving.compensation [m.NeBot] {d : Option ℝ} (T : L.Moving m A B U p d)
    (ord : β × ℂ → Y) (i k) (hr : 0 < r) (C : ℝ) :
    ∀ᶠ x in T.points k (T.zone i), L.Compensation i (T.point ord x) r C := by
  filter_upwards [T.cost i k (T.zone i) ⟨one_pos,le_rfl⟩ hr (le_max_left 0 C),
    T.here k (T.zone i),(T.val_large i k (T.zone i)).eventually_ge_atTop 0] with x hc hx hv
  let D := T.D x.1
  have hs := D.zone_sector i hx.1
  have hz : 0 ≤ (T.Z i x).re := D.nonneg hs
  refine ⟨hz,fun j s hj ho hl ht => ?_⟩
  have hw : D.Allowed i 1 x.2 (compensated j s (T.point ord x)) := by
    simp only [Moving.point,Moving.Z,TestPath.Z,compensated_eq]
    exact .cutoff i j s le_rfl hs hj ho hl ht ((D.motion i).buffer _ hx.1)
      (fun h => (lt_irrefl _ h).elim)
  obtain ⟨hu,_,_,hh⟩ := hc _ hw
  exact ⟨hu,(mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right hv)
    (by change 0 ≤ 1+(T.Z i x).re; linarith) (le_max_left _ _)).trans hh⟩

end Hilbert16.Flags.Layout

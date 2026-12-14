module

public import Hilbert16.Flags.Freezing.Tests
public import Hilbert16.Flags.Freezing.Price

@[expose] public section

/-! Simultaneous jet bounds for finitely many row formulas. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K : ℝ}


lemma JetDamped.majorant (L : Layout f l n) (i : Fin (n+1)) (z : Point n Y) (r : ℝ) :
    ∃ D ≥ 0,L.JetDamped i z r D ∧ ∀ v,L.JetDamped i z r v → v ≤ D := by
  let g := fun p : Fin (n+1) × Option (Fin (n+1)) => Real.exp (-r*compensated p.1 p.2 z)
  let s := (insert 0 (Finset.univ.image g)).filter (L.JetDamped i z r)
  have h : 0 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,.zero⟩
  have hn := Finset.nonempty_of_ne_empty (Finset.ne_empty_of_mem h)
  refine ⟨s.max' hn,s.le_max' 0 h,(Finset.mem_filter.mp (s.max'_mem hn)).2,fun v hv => ?_⟩
  cases hv with
  | zero => exact s.le_max' 0 h
  | cutoff j b hj ho hl hs hb =>
    refine hb.trans (s.le_max' _ (Finset.mem_filter.mpr ⟨?_,.cutoff j b hj ho hl hs le_rfl⟩))
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(j,b),Finset.mem_univ _,rfl⟩)

lemma JetDamped.changeOrd {Z : Type} {a : Z} {v : ℝ} (h : L.JetDamped i z r v) :
    L.JetDamped i (z.1,a) r v := by
  cases h with
  | zero => exact .zero
  | cutoff j s hj ho hl hs hb => exact .cutoff j s hj ho hl hs hb

lemma jet_const_cost {u : ℝ} (hu : 1 ≤ u) (W : ℝ) : W ≤ Real.exp (|W| *u) :=
  (le_abs_self _).trans ((le_mul_of_one_le_right (abs_nonneg _) hu).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

lemma jet_pow_cost {u : ℝ} (hu : 1 ≤ u) (W c d : ℝ) (N : ℕ) :
    W * Real.exp (d*u) * (2*Real.exp (c*u))^N ≤ Real.exp ((|W|+d+N*(2+c))*u) := by
  rw [show (|W|+d+N*(2+c))*u= |W| *u+d*u+N*(2*u+c*u) by ring,
    Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_add]
  have h := jet_const_cost hu 2
  rw [abs_of_nonneg (by norm_num)] at h
  gcongr
  exact jet_const_cost hu _

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}


lemma FrozenAt.weaken (h : L.FrozenAt bg i F S N r C z) {r' C' : ℝ}
    (hm : L.Compensation i z t K) (hr : r' ≤ r) (hc : C ≤ C') :
    L.FrozenAt bg i F S N r' C' z := by
  have hz := hm.nonneg
  refine ⟨h.reads,h.smooth,h.hol,h.agrees,h.growth.trans ?_,hm.reduce h.error hr ?_ le_rfl⟩
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (by linarith))
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma Moving.freeze_simul [m.NeBot] {A B U p e : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {F : ι → Point n Y → ℂ} {S : ι → RowFormula n Y}
    (h : ∀ j,∃ r > 0,∃ C,∀ᶠ x in T.points 0 (T.active i e),L.FrozenAt bg i (F j) (S j) N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x)) :
    ∃ r > 0,∃ C ≥ 0,∀ᶠ x in T.points 0 (T.active i e),∀ j,L.FrozenAt bg i (F j) (S j) N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x) := by
  choose r hr C hc using h
  let s := insert 1 (Finset.univ.image r)
  have hn : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hp : 0 < s.min' hn := by
    rcases Finset.mem_insert.mp (s.min'_mem hn) with h|h
    · rw [h];exact one_pos
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
    rw [← he];exact hr j
  refine ⟨_,hp,∑ j,|C j|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  filter_upwards [eventually_all.mpr hc,(T.compensation ord i 0 one_pos 0).filter_mono (T.active_zone i e 0)]
    with x hx hm j
  refine (hx j).weaken hm (s.min'_le _ (by simp [s])) (jetPrice_le hm.nonneg ((le_abs_self _).trans ?_))
  exact Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

lemma Moving.Frozen_price [m.NeBot] {A B U p e : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y}
    (h : ∃ r > 0,∃ C,∀ᶠ x in T.points 0 (T.active i e),L.FrozenAt bg i F S N r C (T.point ord x)) :
    ∃ r > 0,∃ C,∀ᶠ x in T.points 0 (T.active i e),
      L.FrozenAt bg i F S N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x) := by
  obtain ⟨r,hr,C,hc⟩ := h
  refine ⟨r,hr,|C|,?_⟩
  filter_upwards [hc,(T.compensation ord i 0 one_pos 0).filter_mono (T.active_zone i e 0)] with x hx hm
  exact hx.weaken hm le_rfl ((le_abs_self C).trans (jetPrice_grows hm.nonneg (abs_nonneg C)))

end Hilbert16.Flags.Layout

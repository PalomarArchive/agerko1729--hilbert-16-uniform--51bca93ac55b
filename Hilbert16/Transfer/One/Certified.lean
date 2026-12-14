module

public import Hilbert16.Transfer.One.Coefficients

@[expose] public section

/-! From the analytic layer approximation to one
coefficient tree, independent of the test and its budgets. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}

namespace Model
variable (P : L.Model bg J) {i : Fin (n+1)} {V : Point n Y → ℂ}

def Carries (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∃ D : Tree n Y (i.val+1), D.root = V ∧ D.Legal J ∧ ∀ A, P.Safe A → L.FitsAll A bg J D i.isLt

lemma lower (hi : i ≠ 0) (hc : P.Carries (prev i) V) :
    ∃ D : Tree n Y i.val, D.root = V ∧ D.Legal J ∧ ∀ A, P.Safe A → L.FitsAll A bg J D i.isLt.le := by
  have ht : (prev i).val+1 = i.val := by have h : i.val ≠ 0 := fun h => hi (Fin.ext h); unfold prev; simp only; omega
  have h : ∀ q (hq : q ≤ n+1), (prev i).val+1 = q →
      ∃ D : Tree n Y q, D.root = V ∧ D.Legal J ∧ ∀ A, P.Safe A → L.FitsAll A bg J D hq := by
    rintro q hq rfl
    exact hc
  exact h _ _ ht

variable [l.NeBot]

lemma carry_row (v : ℕ) (hi : L.child P.r ≤ i) (hr : i < P.r) : P.Carries i (P.row i v) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨P.released v,rfl,P.released_legal v,fun _ h => P.released_fits v h⟩
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have hp := prev_lt hz
    obtain ⟨D,hd,hl,hf⟩ := P.lower hz (ih _ hp (le_prev hi) (hp.trans hr))
    let t := (v:ℝ)*P.γ*P.c i
    let Q := Transfer.Index.single t
    refine ⟨Q.node (fun _ => D) (P.row i v),rfl,Q.node_legal _ (fun _ => hl),?_⟩
    intro A h β m _ B U p T ord K H
    obtain ⟨_,_,_,he,_⟩ := P.passage H h
    refine T.fits_single H.band H.subset hl (hf _ h T H) ?_ t ?_
    · rw [P.row_read]; exact he.row_regular hi.le hr v
    rw [hd,P.row_read,P.row_read]
    exact T.peel hz

lemma carry_rate : P.Carries P.r P.value := by
  have hl := L.child_lt P.dep
  have hz := ((Fin.zero_le _).trans_lt hl).ne'
  choose D hd hp hf using (fun v => P.lower hz (P.carry_row v (le_prev hl) (prev_lt hz)))
  let Q := Transfer.Index.actions P.pos P.rate
  refine ⟨Q.node D P.value,rfl,Q.node_legal D hp,?_⟩
  intro A h β m _ B U p T ord K H
  obtain ⟨_,_,C,he,hb⟩ := P.passage H h
  refine T.fits_index Q D H.band H.subset hp (fun u => hf u _ h T H)
    (.of_hol (hb.mono fun _ h => h.1) (.bounded (hb.mono fun _ h => h.2))) ?_
  intro d ε he'
  have ht := (tendsto_natCast_atTop_atTop.atTop_mul_const P.pos).atTop_mul_const P.rate
  obtain ⟨v,hv⟩ := (ht.eventually_gt_atTop d).exists
  have hv' : d < Moving.frequency P.γ P.ρ (v+1) := hv.trans (Moving.frequency_strict P.pos P.rate (Nat.lt_succ_self _))
  refine ⟨Finset.range (v+1),fun k hk => ?_,?_⟩
  · exact Finset.mem_range.mpr ((Moving.frequency_strict P.pos P.rate).lt_iff_lt.mp
      (((Q.mem_cut _ _).mp hk).trans_lt hv'))
  simp only [hd,P.row_read]
  exact he.extraction he' hv'

lemma carry_above (hi : P.r ≤ i) : P.Carries i P.value := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact P.carry_rate
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    obtain ⟨D,hd,hl,hf⟩ := P.lower hz (ih _ (prev_lt hz) (le_prev hi))
    let Q := Transfer.Index.single 0
    refine ⟨Q.node (fun _ => D) P.value,rfl,Q.node_legal _ (fun _ => hl),?_⟩
    intro A h β m _ B U p T ord K H
    obtain ⟨_,_,_,_,hb⟩ := P.passage H h
    have he := hb.filter_mono (T.zone_le hi.le 0)
    refine T.fits_single H.band H.subset hl (hf _ h T H)
      (.of_hol (he.mono fun _ h => h.1) (.bounded (he.mono fun _ h => h.2))) 0 ?_
    rw [hd]
    funext x
    simp [Expansion.weight]

theorem certified : ∃ D : Tree n Y (n+1), D.root = P.value ∧ L.Certified bg J D le_rfl ∧
    ∀ᶠ A in atTop, L.HoloAll A bg J D.root := by
  obtain ⟨D,hd,hl,hf⟩ := P.carry_above (Fin.le_last P.r)
  refine ⟨D,hd,⟨hl,P.safe.mono fun _ h => hf _ h⟩,?_⟩
  rw [hd]
  filter_upwards [P.safe] with A h
  intro β m _ B U p T ord K H
  obtain ⟨_,_,_,_,hb⟩ := P.passage H h
  exact (hb.filter_mono (T.zone_le (Fin.le_last P.r) 0)).mono fun _ h => h.1

end Model
end Hilbert16.Flags.Layout


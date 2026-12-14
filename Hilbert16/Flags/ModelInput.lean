module

public import Hilbert16.Flags.ModelCenter
public import Hilbert16.Flags.RegularTransfer

@[expose] public section

/-!
# Clean certified expansions of one-rate transfers

Higher actions may have signed children. Only the zero
action needs a clean and concentrated chain of coefficients.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Model
open Transfer Generated
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} (P : L.Model bg J) {q : ℕ}

structure Centered (D : Tree n Y q) (h : q ≤ n+1) : Prop where
  clean : D.Clean
  center : D.centerValue = P.base
  concentrates : ∀ A, P.Safe A → L.ConcentratesAll A bg J D h

def Centers (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∃ D : Tree n Y (i.val+1), D.root = V ∧ D.Legal J ∧
    (∀ A, P.Safe A → L.FitsAll A bg J D i.isLt) ∧ P.Centered D i.isLt

variable {i : Fin (n+1)} {V : Point n Y → ℂ}

lemma lower_center (hi : i ≠ 0) (hc : P.Centers (prev i) V) :
    ∃ D : Tree n Y i.val, D.root = V ∧ D.Legal J ∧
      (∀ A, P.Safe A → L.FitsAll A bg J D i.isLt.le) ∧ P.Centered D i.isLt.le := by
  have ht : (prev i).val+1 = i.val := by have h : i.val ≠ 0 := fun h => hi (Fin.ext h); unfold prev; simp only; omega
  have h : ∀ q (hq : q ≤ n+1), (prev i).val+1 = q →
      ∃ D : Tree n Y q, D.root = V ∧ D.Legal J ∧
        (∀ A, P.Safe A → L.FitsAll A bg J D hq) ∧ P.Centered D hq := by
    rintro q hq rfl
    exact hc
  exact h _ _ ht

def NearBase (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.Safe A →
    Tendsto (T.eval ord V - P.base ∘ ord) (T.points 0 (T.zone i)) (𝓝 0)

lemma centered_step {D : Tree n Y (i.val+1)} (hd : 0 ∈ lowerBounds D.support.set)
    (hc : P.Centered (D.next 0) i.isLt.le) (hf : P.NearBase i D.root) :
    P.Centered D i.isLt := by
  refine ⟨⟨hd,hc.clean⟩,hc.center,?_⟩
  intro A h β m _ B U p T ord K hi
  refine ⟨?_,hc.concentrates A h T hi⟩
  intro k hk y hy ho
  have ht := (P.analytic_base _ (hi.subset hy)).continuousAt.tendsto.comp ho
  have he := ((hf T hi h).mono_left (hk.trans (T.annulus_zone _ _))).add ht
  simp only [Pi.sub_apply,sub_add_cancel,zero_add] at he
  rw [Tree.centerValue,hc.center]
  exact he

lemma centered_single {D : Tree n Y i.val} (hc : P.Centered D i.isLt.le) (hf : P.NearBase i V) :
    P.Centered ((Index.single 0).node (fun _ => D) V) i.isLt := by
  refine P.centered_step (by rintro _ ⟨_,rfl⟩; exact le_rfl) ?_ hf
  change P.Centered ((Index.single 0).next (fun _ => D) ((Index.single 0).rate ())) _
  rw [Index.next_rate]
  exact hc

lemma near_value (hi : P.r ≤ i) : P.NearBase i P.value := by
  intro β m _ A B U p T ord K h hs
  exact (P.endpoint_base h hs).mono_left (T.zone_le hi 0)

variable [l.NeBot]

lemma near_row (hi : L.child P.r ≤ i) : P.NearBase i (P.row i 0) := by
  intro β m _ A B U p T ord K h hs
  exact (P.row_base h hs i).mono_left (T.zone_le hi 0)

lemma center_row (hi : L.child P.r ≤ i) (hr : i < P.r) : P.Centers i (P.row i 0) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · refine ⟨P.released 0,rfl,P.released_legal 0,fun _ h => P.released_fits 0 h,?_⟩
      exact P.centered_step P.clean_released.1 ⟨P.released_next.clean,P.released_next.center,
        fun _ _ => concentrates_stationary P.released_next P.analytic_base _⟩ (P.near_row le_rfl)
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    obtain ⟨D,hd,hl,hf,hc⟩ := P.lower_center hz (ih _ (prev_lt hz) (le_prev hi) ((prev_lt hz).trans hr))
    let Q := Index.single 0
    refine ⟨Q.node (fun _ => D) _,rfl,Q.node_legal _ (fun _ => hl),?_,P.centered_single hc (P.near_row hi.le)⟩
    intro A h β m _ B U p T ord K H
    obtain ⟨_,_,_,he,_⟩ := P.passage H h
    refine T.fits_single H.band H.subset hl (hf _ h T H) ?_ 0 ?_
    · rw [P.row_read]; exact he.row_regular hi.le hr 0
    rw [hd,P.row_read,P.row_read]
    rw [T.peel hz,Nat.cast_zero,zero_mul,zero_mul]
    rfl

lemma center_rate : P.Centers P.r P.value := by
  have hl := L.child_lt P.dep
  have hz := ((Fin.zero_le _).trans_lt hl).ne'
  have hd (v : ℕ) : ∃ D : Tree n Y P.r.val, D.root = P.row (prev P.r) v ∧ D.Legal J ∧
      (∀ A, P.Safe A → L.FitsAll A bg J D P.r.isLt.le) ∧ (v=0 → P.Centered D P.r.isLt.le) := by
    by_cases hv : v=0
    · subst v
      obtain ⟨D,hd,hl,hf,hc⟩ := P.lower_center hz (P.center_row (le_prev hl) (prev_lt hz))
      exact ⟨D,hd,hl,hf,fun _ => hc⟩
    obtain ⟨D,hd,hl,hf⟩ := P.lower hz (P.carry_row v (le_prev hl) (prev_lt hz))
    exact ⟨D,hd,hl,hf,fun he => (hv he).elim⟩
  choose D hd hp hf hc using hd
  let Q := Index.actions P.pos P.rate
  have h₀ : Q.rate 0 = 0 := by simp [Q,Index.actions,Moving.frequency]
  refine ⟨Q.node D P.value,rfl,Q.node_legal D hp,?_,?_⟩
  · intro A h β m _ B U p T ord K H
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
  refine P.centered_step ?_ ?_ (P.near_value le_rfl)
  · rintro _ ⟨v,rfl⟩
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.pos.le) P.rate.le
  change P.Centered (Q.next D 0) _
  rw [← h₀,Index.next_rate]
  exact hc 0 rfl

lemma center_above (hi : P.r ≤ i) : P.Centers i P.value := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact P.center_rate
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    obtain ⟨D,hd,hl,hf,hc⟩ := P.lower_center hz (ih _ (prev_lt hz) (le_prev hi))
    let Q := Index.single 0
    refine ⟨Q.node (fun _ => D) _,rfl,Q.node_legal _ (fun _ => hl),?_,P.centered_single hc (P.near_value hi.le)⟩
    intro A h β m _ B U p T ord K H
    obtain ⟨_,_,_,_,hb⟩ := P.passage H h
    have he := hb.filter_mono (T.zone_le hi.le 0)
    refine T.fits_single H.band H.subset hl (hf _ h T H)
      (.of_hol (he.mono fun _ h => h.1) (.bounded (he.mono fun _ h => h.2))) 0 ?_
    rw [hd]
    funext x
    simp [Expansion.weight]

theorem centered_certified : ∃ D : Tree n Y (n+1), D.root = P.value ∧ P.Centered D le_rfl ∧
    L.Certified bg J D le_rfl ∧ ∀ᶠ A in atTop, L.HoloAll A bg J D.root := by
  obtain ⟨D,hd,hl,hf,hc⟩ := P.center_above (Fin.le_last P.r)
  obtain ⟨D',hd',_,hh⟩ := P.certified
  refine ⟨D,hd,hc,⟨hl,P.safe.mono fun _ h => hf _ h⟩,?_⟩
  rw [hd,← hd']
  exact hh

end Hilbert16.Flags.Layout.Model

namespace Hilbert16.Elimination.Flagged.SliceMap
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} {C : Flagged x}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (S : C.SliceMap Y) {g : C.box.Scalar} {J : Set Y}

theorem ready_model (P : C.layout.Model S.bg J) (hj : S.lift ⁻¹' J ∈ 𝓝 C.box.b)
    (hv : ∀ᶠ w in C.box.nearby, P.value (C.pointAt S.lift w) = g w) :
    S.Ready g (P.base (S.lift C.box.b)).re := by
  obtain ⟨D,hd,hc,hf,hh⟩ := P.centered_certified
  have ht := image_preimage_subset S.lift J
  refine ⟨D,⟨⟨⟨_,hj,hf.restrict ht,hh.mono fun _ ha => ha.restrict ht⟩,?_⟩,
    hc.clean,_,hj,P.safe.mono fun A hs => ConcentratesAll.restrict (hc.concentrates A hs) ht⟩,?_⟩
  · rwa [hd]
  rw [hc.center]

end Hilbert16.Elimination.Flagged.SliceMap


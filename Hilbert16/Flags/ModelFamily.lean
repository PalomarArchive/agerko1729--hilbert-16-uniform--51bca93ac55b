module

public import Hilbert16.Flags.ModelJoint
public import Hilbert16.Flags.GermValue

@[expose] public section

/-! Joint transfer certification for the full one-rate model, including
signed Gevrey rows and their infinitely many lower coefficients. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type*} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {A B U p : ℝ}

namespace Moving
variable {β : Type} {m : Filter β} (T : L.Moving m A B U p) {ord : β × ℂ → Y}
  {V : Point n Y → ℂ} {h : q+1 ≤ n+1} {I : Type}

omit [NormedSpace ℂ Y] in
lemma joint_index_row (Q : Index I) {G : I → Tree n Y q} (hv : T.JointRow ord (top h) V)
    (hg : ∀ t, T.JointRows ord (G t) ((Nat.le_succ _).trans h)) : T.JointRows ord (Q.node G V) h := by
  refine ⟨hv,fun t => ?_⟩
  change T.JointRows ord (Q.next G t) _
  unfold Index.next
  split
  · exact hg _
  exact T.joint_zero _

omit [NormedSpace ℂ Y] in
lemma joint_index (Q : Index I) {G : I → Tree n Y q} (hv : T.Joint ord (top h) V)
    (hg : ∀ t, T.JointRows ord (G t) ((Nat.le_succ _).trans h)) : T.JointRows ord (Q.node G V) h :=
  T.joint_index_row Q hv.row hg

omit [NormedSpace ℂ Y] in
lemma joint_collect_row {G : I → Tree n Y (q+1)} (Q : Tree.Local G) (hv : T.JointRow ord (top h) V)
    (hg : ∀ t, T.JointRows ord (G t) h) : T.JointRows ord (Q.collect V) h :=
  ⟨hv,fun t => T.joint_sum _ (fun j _ => (hg j).2 t)⟩

omit [NormedSpace ℂ Y] in
lemma joint_collect {G : I → Tree n Y (q+1)} (Q : Tree.Local G) (hv : T.Joint ord (top h) V)
    (hg : ∀ t, T.JointRows ord (G t) h) : T.JointRows ord (Q.collect V) h :=
  T.joint_collect_row Q hv.row hg

end Moving

namespace Model
variable [IsScalarTower ℝ ℂ Y] [l.NeBot] (P : L.Model bg J) {i : Fin (n+1)}

lemma coefficient_joint (v k) (h : P.Safe A) : L.JointAll A bg J (P.coefficient v k) (L.child P.r).isLt := by
  intro β m _ B U p T ord K hi
  exact T.joint_generated _ _ h.1 h.2.2.2 hi.band fun _ hy u =>
    analytic_rowFn _ _ _ P.rate (P.affine _ (hi.subset hy))
      (fun i => P.background i _ (hi.subset hy)) (P.analytic _ _ (Nat.le_of_lt_succ u.isLt) _ _ (hi.subset hy))

lemma released_joint (v) (hs : P.Safe A) : L.JointAll A bg J (P.released v) (L.child P.r).isLt := by
  intro β m _ B U p T ord K hi
  exact T.joint_collect _ (P.joint_row hi hs le_rfl (L.child_lt P.dep) v) (fun k => P.coefficient_joint v k hs T hi)

structure Checked (v : ℕ) (V : Point n Y → ℂ) (D : Tree n Y q) (h : q ≤ n+1) : Prop where
  eq : D.root = V
  legal : D.Legal J
  fits : ∀ A, P.Safe A → L.FitsAll A bg J D h
  joint : ∀ A, P.Safe A → L.JointAll A bg J D h
  center : v = 0 → P.Centered D h

def Builds (v : ℕ) (i : Fin (n+1)) (V : Point n Y → ℂ) := ∃ D : Tree n Y (i.val+1), P.Checked v V D i.isLt

omit [IsScalarTower ℝ ℂ Y] [l.NeBot] in
lemma lower_checked {v V} (hi : i ≠ 0) (hc : P.Builds v (prev i) V) :
    ∃ D : Tree n Y i.val, P.Checked v V D i.isLt.le := by
  have ht : (prev i).val+1 = i.val := by have h : i.val ≠ 0 := fun h => hi (Fin.ext h); unfold prev; simp only; omega
  have h : ∀ q (hq : q ≤ n+1), (prev i).val+1 = q → ∃ D : Tree n Y q, P.Checked v V D hq := by
    rintro q hq rfl
    exact hc
  exact h _ _ ht

lemma checked_released (v : ℕ) : P.Checked v (P.row (L.child P.r) v) (P.released v) (L.child P.r).isLt := by
  refine ⟨rfl,P.released_legal v,fun _ h => P.released_fits v h,fun _ h => P.released_joint v h,?_⟩
  rintro rfl
  exact P.centered_step P.clean_released.1 ⟨P.released_next.clean,P.released_next.center,
    fun _ _ => concentrates_stationary P.released_next P.analytic_base _⟩ (P.near_row le_rfl)

lemma checked_row_nodes (v : ℕ) (hi : L.child P.r < i) (hr : i < P.r) (D : Tree n Y i.val)
    (hd : P.Checked v (P.row (prev i) v) D i.isLt.le) :
    P.Checked v (P.row i v) ((Index.single ((v:ℝ)*P.γ*P.c i)).node (fun _ => D) (P.row i v)) i.isLt := by
  have hz := ((Fin.zero_le _).trans_lt hi).ne'
  let t := (v:ℝ)*P.γ*P.c i
  let Q := Index.single t
  refine ⟨rfl,Q.node_legal _ (fun _ => hd.legal),?_,?_,?_⟩
  · intro A h β m _ B U p T ord K H
    obtain ⟨_,_,_,he,_⟩ := P.passage H h
    refine T.fits_single H.band H.subset hd.legal (hd.fits _ h T H) ?_ t ?_
    · rw [P.row_read]; exact he.row_regular hi.le hr v
    rw [hd.eq,P.row_read,P.row_read]
    exact T.peel hz
  · intro A h β m _ B U p T ord K H
    exact T.joint_index _ (P.joint_row H h hi.le hr v) (fun _ => hd.joint _ h T H)
  rintro rfl
  simp only [Nat.cast_zero,zero_mul]
  exact P.centered_single (hd.center rfl) (P.near_row hi.le)

lemma checked_row (v : ℕ) (hi : L.child P.r ≤ i) (hr : i < P.r) : P.Builds v i (P.row i v) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨_,P.checked_released v⟩
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have hp := prev_lt hz
    obtain ⟨D,hd⟩ := P.lower_checked hz (ih _ hp (le_prev hi) (hp.trans hr))
    exact ⟨_,P.checked_row_nodes v hi hr D hd⟩

omit [l.NeBot] in
lemma checked_rate_nodes (D : ℕ → Tree n Y P.r.val)
    (hd : ∀ v, P.Checked v (P.row (prev P.r) v) (D v) P.r.isLt.le) :
    P.Checked 0 P.value ((Index.actions P.pos P.rate).node D P.value) P.r.isLt := by
  let Q := Index.actions P.pos P.rate
  have h₀ : Q.rate 0 = 0 := by simp [Q,Index.actions,Moving.frequency]
  refine ⟨rfl,Q.node_legal D (fun u => (hd u).legal),?_,?_,?_⟩
  · intro A h β m _ B U p T ord K H
    obtain ⟨_,_,C,he,hb⟩ := P.passage H h
    refine T.fits_index Q D H.band H.subset (fun u => (hd u).legal) (fun u => (hd u).fits _ h T H)
      (.of_hol (hb.mono fun _ h => h.1) (.bounded (hb.mono fun _ h => h.2))) ?_
    intro d ε he'
    have ht := (tendsto_natCast_atTop_atTop.atTop_mul_const P.pos).atTop_mul_const P.rate
    obtain ⟨v,hv⟩ := (ht.eventually_gt_atTop d).exists
    have hv' : d < Moving.frequency P.γ P.ρ (v+1) := hv.trans (Moving.frequency_strict P.pos P.rate (Nat.lt_succ_self _))
    refine ⟨Finset.range (v+1),fun k hk => ?_,?_⟩
    · exact Finset.mem_range.mpr ((Moving.frequency_strict P.pos P.rate).lt_iff_lt.mp
        (((Q.mem_cut _ _).mp hk).trans_lt hv'))
    have heq := fun u => (hd u).eq
    simp only [heq,P.row_read]
    exact he.extraction he' hv'
  · intro A h β m _ B U p T ord K H
    exact T.joint_index _ (P.joint_value H h le_rfl) (fun u => (hd u).joint _ h T H)
  intro _
  refine P.centered_step ?_ ?_ (P.near_value le_rfl)
  · rintro _ ⟨v,rfl⟩
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.pos.le) P.rate.le
  change P.Centered (Q.next D 0) _
  rw [← h₀,Index.next_rate]
  exact (hd 0).center rfl

lemma checked_rate : P.Builds 0 P.r P.value := by
  have hl := L.child_lt P.dep
  have hz := ((Fin.zero_le _).trans_lt hl).ne'
  choose D hd using (fun v => P.lower_checked hz (P.checked_row v (le_prev hl) (prev_lt hz)))
  exact ⟨_,P.checked_rate_nodes D hd⟩

omit [l.NeBot] in
lemma checked_above_nodes (hi : P.r < i) (D : Tree n Y i.val) (hd : P.Checked 0 P.value D i.isLt.le) :
    P.Checked 0 P.value ((Index.single 0).node (fun _ => D) P.value) i.isLt := by
  let Q := Index.single 0
  refine ⟨rfl,Q.node_legal _ (fun _ => hd.legal),?_,?_,
    fun _ => P.centered_single (hd.center rfl) (P.near_value hi.le)⟩
  · intro A h β m _ B U p T ord K H
    obtain ⟨_,_,_,_,hb⟩ := P.passage H h
    have he := hb.filter_mono (T.zone_le hi.le 0)
    refine T.fits_single H.band H.subset hd.legal (hd.fits _ h T H)
      (.of_hol (he.mono fun _ h => h.1) (.bounded (he.mono fun _ h => h.2))) 0 ?_
    rw [hd.eq]
    funext x
    simp [Expansion.weight]
  intro A h β m _ B U p T ord K H
  exact T.joint_index _ (P.joint_value H h hi.le) (fun _ => hd.joint _ h T H)

lemma checked_above (hi : P.r ≤ i) : P.Builds 0 i P.value := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact P.checked_rate
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    obtain ⟨D,hd⟩ := P.lower_checked hz (ih _ (prev_lt hz) (le_prev hi))
    exact ⟨_,P.checked_above_nodes hi D hd⟩

theorem family : ∃ D, L.Family bg J D ∧ D.root = P.value ∧ D.centerValue = P.base := by
  obtain ⟨D,hd⟩ := P.checked_above (Fin.le_last P.r)
  have hc := hd.center rfl
  refine ⟨D,⟨⟨hd.legal,P.safe.mono fun _ h => hd.fits _ h⟩,hc.clean,P.safe.mono (fun _ h => hc.concentrates _ h),
    P.safe.mono (fun _ h => hd.joint _ h),?_⟩,hd.eq,hc.center⟩
  rw [hd.eq]
  exact P.safe.mono fun _ h => P.outer h

theorem germ {y : Y} (hj : J ∈ 𝓝 y) : L.GermValue bg y P.value P.base := by
  obtain ⟨D,hD,hv,hc⟩ := P.family
  exact ⟨D,⟨J,hj,hD⟩,EventuallyEq.of_eq hv,EventuallyEq.of_eq hc⟩

end Model
end Hilbert16.Flags.Layout






module

public import Hilbert16.Transfer.Comparable.Build

@[expose] public section

/-! Flag expansion of the analytic two-clock scalar transfer in the
comparable case, with uniform concentration and joint parameter estimates. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I} 
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {q : ℕ}
def Carries (q : ℕ) (hq : q ≤ n+1) := ∃ D : Tree n Y q,
  D.root = P.value ∧ P.Works D hq ∧ P.Centered D hq

lemma carry_node {κ : Type} (S : Transfer.Index κ) (D : κ → Tree n Y i.val)
    (h₀ : r ≤ i) (o : κ) (he : S.rate o=0) (hp : ∀ v, 0 ≤ S.rate v)
    (hw : ∀ v, P.Works (D v) i.isLt.le) (hc : P.Centered (D o) i.isLt.le)
    (hf : ∀ A, P.Safe A → L.FitsAll A bg J (S.node D P.value) i.isLt) :
    P.Carries (i.val+1) i.isLt := by
  have h : (S.node D P.value).next 0 = D o := by
    change S.next D 0 = D o
    rw [← he,Index.next_rate]
  have hy : (S.node D P.value).centerValue = P.base := by rw [Tree.centerValue,h,hc.center]
  refine ⟨S.node D P.value,rfl,⟨S.node_legal _ (fun v => (hw v).legal),hf,?_⟩,⟨⟨?_,?_⟩,hy,?_⟩⟩
  · intro A hs β m _ B U p T ord K hK
    refine ⟨(P.joint hK hs h₀).row,fun t => ?_⟩
    change T.JointRows ord (S.next D t) _
    unfold Index.next
    split
    · exact (hw _).joint A hs T hK
    exact T.joint_zero _
  · rintro t ⟨v,rfl⟩; exact hp v
  · rw [h]; exact hc.clean
  intro A hs β m _ B U p T ord K hK
  refine ⟨?_,?_⟩
  · intro k hk y hy' ho
    rw [hy]
    exact P.near hK hs ((hk.trans (T.annulus_zone _ _)).trans (T.zone_le h₀ 0)) hy' ho
  rw [h]
  exact hc.limit A hs T hK

variable [l.NeBot]

lemma carry_rate : P.Carries (r.val+1) r.isLt := by
  choose D hd hw hc using P.releases
  let S := P.R.spectrum P.rate
  refine P.carry_node S D le_rfl P.R.origin (zero_mul _) (fun v =>
    mul_nonneg (P.R.key_pos v) P.rate.le) hw (hc _ rfl) ?_
  intro A hs β m _ B U p T ord K hK
  exact T.fits_index S D hK.band hK.subset (fun v => (hw v).legal)
    (fun v => (hw v).fits A hs T hK) (P.regular hK hs le_rfl) (P.extract hK hs hd)

lemma carry_above (hi : r ≤ i) : P.Carries (i.val+1) i.isLt := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact P.carry_rate
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have ht : (prev i).val+1 = i.val := by
      have h : i.val ≠ 0 := fun he => hz (Fin.ext he)
      unfold prev; simp only; omega
    have hr : P.Carries i.val i.isLt.le := by simpa only [ht] using ih _ (prev_lt hz) (le_prev hi)
    obtain ⟨D,hd,hw,hc⟩ := hr
    refine P.carry_node (Index.single 0) (fun _ => D) hi.le () rfl (fun _ => le_rfl)
      (fun _ => hw) hc ?_
    intro A hs β m _ B U p T ord K hK
    refine T.fits_single hK.band hK.subset hw.legal (hw.fits A hs T hK) (P.regular hK hs hi.le) 0 ?_
    rw [hd]
    funext x
    simp [Expansion.weight]

theorem family : ∃ D : Tree n Y (n+1), D.root=P.value ∧ D.centerValue=P.base ∧ L.Family bg J D := by
  obtain ⟨D,hd,hw,hc⟩ := P.carry_above (Fin.le_last r)
  refine ⟨D,hd,hc.center,⟨hw.legal,P.safe.mono hw.fits⟩,hc.clean,P.safe.mono hc.limit,
    P.safe.mono hw.joint,?_⟩
  rw [hd]
  filter_upwards [P.safe] with A h
  intro β m _ B U p T ord K H
  exact (P.analytic H h).filter_mono (T.zone_le (Fin.le_last r) 0)

end Comparable
end Hilbert16.Flags.Layout


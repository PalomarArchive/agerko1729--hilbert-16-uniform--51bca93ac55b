module

public import Hilbert16.Flags.Freezing.Generated
public import Hilbert16.Flags.Freezing.Slope

@[expose] public section

/-! Simultaneous collar, side and frozen estimates for the
comparable two-rate transfer. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {i r : Fin (n+1)} {M A B U p e : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {T : L.Moving m A B U p} {ord : β × ℂ → Y}
  {V : L.View bg J r} {I : Type} {S : Cluster.Letters I} {F : Cluster.Family S J}
namespace Comparable
variable (P : Comparable V F)


variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
def ReleasesFrozen (M : ℝ) (v : P.R.Keys) (q : ℕ) (hq : q ≤ n+1) := ∃ D : Tree n Y q,
  (∀ x ∈ P.valid, P.row v x = D.root x) ∧ P.Works D hq ∧
  L.SideTree bg J D hq ∧ L.FreezingOnTree M bg J D hq ∧ (∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K r) (height r) D.root) ∧ (v = P.R.origin → P.Centered D hq)

theorem releases_frozen [l.NeBot] (hM : ∀ A ≥ M,P.Safe A) (v : P.R.Keys) : P.ReleasesFrozen M v r.val r.isLt.le := by
  have ht : (prev r).val+1 = r.val := by
    have h : r.val ≠ 0 := fun he => V.nonzero (Fin.ext he)
    unfold prev; simp only; omega
  suffices P.ReleasesFrozen M v ((prev r).val+1) (prev r).isLt by simpa only [ht] using this
  have sv {C : Type} [Fintype C] (s : C → Exponent ((prev r).val+1))
      {H : C → Space Y V.Slots ℂ → ℂ} (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
      ∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K r) (height r)
        (Tree.generated (prev r).isLt (V.book.gen s) H).root := by
    intro K hK hc
    have he : (prev r).val+1+1 ≤ n+1 := by rw [ht]; exact r.isLt
    have hh := side_child_generated (L := L) (bg := bg) he (V.book.gen s) (fun _ hy => ha _ (hK hy)) hc
    rwa [show top he = r from Fin.ext ht] at hh
  have sf {C : Type} [Fintype C] (s : C → Exponent ((prev r).val+1))
      {H : C → Space Y V.Slots ℂ → ℂ} (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
      L.FreezingOnTree M bg J (Tree.generated (prev r).isLt (V.book.gen s) H) (prev r).isLt :=
    FreezingOnTree.generated (hM M le_rfl).1 _ _ (fun A hA => (hM A hA).2.2.2) ha
  by_cases he : v = P.R.origin
  · subst v
    obtain ⟨H,ha,hc,hv⟩ := P.origin_plain
    let s := fun _ : Unit => (0:Exponent ((prev r).val+1))
    let h := (prev r).isLt
    let D := Tree.generated h (V.book.gen s) (fun _ => H)
    have he := center_generated (L := L) (bg := bg) h (V.book.gen s) () (fun _ => Subsingleton.elim _ _)
      rfl (F := fun _ => H) hc (fun _ hy _ => ha _ hy)
    refine ⟨D,?_,P.works_read s (fun _ hy _ => ha _ hy),
      SideTree.generated L bg h _ (fun _ hy _ => ha _ hy),sf s (fun _ hy _ => ha _ hy),sv s (fun _ hy _ => ha _ hy),fun _ =>
      ⟨he.1,he.2.1,fun A h => he.2.2 A h.1 h.2.2.2⟩⟩
    intro x hx
    change P.row _ x = ∑ _u : Unit, Catalogue.word (prev r) 0 x * H (V.book.args x)
    simpa using hv _ hx
  obtain ⟨C,_,s,H,ha,hv⟩ := P.row_read v
  exact ⟨Tree.generated (prev r).isLt (V.book.gen s) H,hv,P.works_read s ha,
    SideTree.generated L bg _ _ ha,sf s ha,sv s ha,fun h => (he h).elim⟩

def CarriesFrozen (M : ℝ) (q : ℕ) (hq : q ≤ n+1) := ∃ D : Tree n Y q,
  D.root = P.value ∧ L.SideTree bg J D hq ∧ L.FreezingOnTree M bg J D hq ∧ P.Works D hq ∧ P.Centered D hq

variable (hJ : IsOpen J) (hM : ∀ A ≥ M,P.Safe A)
include hJ hM

lemma carry_node_frozen {κ : Type} (S : Transfer.Index κ) (D : κ → Tree n Y i.val)
    (h₀ : r ≤ i) (o : κ) (he : S.rate o=0) (hp : ∀ v, 0 ≤ S.rate v)
    (hw : ∀ v, P.Works (D v) i.isLt.le) (hc : P.Centered (D o) i.isLt.le)
    (hu : ∀ v,L.FreezingOnTree M bg J (D v) i.isLt.le)
    (hs : L.SideTree bg J (S.node D P.value) i.isLt)
    (hf : ∀ A, P.Safe A → L.FitsAll A bg J (S.node D P.value) i.isLt) :
    P.CarriesFrozen M (i.val+1) i.isLt := by
  have h : (S.node D P.value).next 0 = D o := by
    change S.next D 0 = D o
    rw [← he,Index.next_rate]
  have hy : (S.node D P.value).centerValue = P.base := by rw [Tree.centerValue,h,hc.center]
  refine ⟨S.node D P.value,rfl,hs,FreezingOnTree.index _ (P.freezing_value hJ hM h₀) hu,⟨S.node_legal _ (fun v => (hw v).legal),hf,?_⟩,⟨⟨?_,?_⟩,hy,?_⟩⟩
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

lemma carry_rate_frozen : P.CarriesFrozen M (r.val+1) r.isLt := by
  choose D hd hw hsd hu hsub hc using P.releases_frozen hM
  let S := P.R.spectrum P.rate
  refine P.carry_node_frozen hJ hM S D le_rfl P.R.origin (zero_mul _) (fun v =>
    mul_nonneg (P.R.key_pos v) P.rate.le) hw (hc _ rfl) hu ?_ ?_
  · exact SideTree.index S (fun K hk hc => SideFit.index_surplus S D (fun v => hsub v K hk hc) (P.side_extract hk hd)) hsd
  intro A hs β m _ B U p T ord K hK
  exact T.fits_index S D hK.band hK.subset (fun v => (hw v).legal)
    (fun v => (hw v).fits A hs T hK) (P.regular hK hs le_rfl) (P.extract hK hs hd)

lemma carry_above_frozen (hi : r ≤ i) : P.CarriesFrozen M (i.val+1) i.isLt := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact P.carry_rate_frozen hJ hM
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have ht : (prev i).val+1 = i.val := by
      have h : i.val ≠ 0 := fun he => hz (Fin.ext he)
      unfold prev; simp only; omega
    have hr : P.CarriesFrozen M i.val i.isLt.le := by simpa only [ht] using ih _ (prev_lt hz) (le_prev hi)
    obtain ⟨D,hd,hsd,hu,hw,hc⟩ := hr
    refine P.carry_node_frozen hJ hM (Index.single 0) (fun _ => D) hi.le () rfl (fun _ => le_rfl)
      (fun _ => hw) hc (fun _ => hu) ?_ ?_
    · exact SideTree.index _ (fun _ hk _ => SideFit.single_zero D hd (P.side_value hi.le hk)) (fun _ => hsd)
    intro A hs β m _ B U p T ord K hK
    refine T.fits_single hK.band hK.subset hw.legal (hw.fits A hs T hK) (P.regular hK hs hi.le) 0 ?_
    rw [hd]
    funext x
    simp [Expansion.weight]

theorem freezing_family : ∃ D : Tree n Y (n+1), D.root=P.value ∧ D.centerValue=P.base ∧ L.Family bg J D ∧ L.SideTree bg J D le_rfl ∧ L.FreezingOnTree M bg J D le_rfl := by
  obtain ⟨D,hd,hsd,hu,hw,hc⟩ := P.carry_above_frozen hJ hM (Fin.le_last r)
  refine ⟨D,hd,hc.center,⟨⟨hw.legal,P.safe.mono hw.fits⟩,hc.clean,P.safe.mono hc.limit,
    P.safe.mono hw.joint,?_⟩,hsd,hu⟩
  rw [hd]
  filter_upwards [P.safe] with A h
  intro β m _ B U p T ord K H
  exact (P.analytic H h).filter_mono (T.zone_le (Fin.le_last r) 0)

end Comparable
end Hilbert16.Flags.Layout

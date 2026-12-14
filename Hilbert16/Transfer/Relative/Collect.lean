module

public import Hilbert16.Transfer.Relative.Support

@[expose] public section

/-! One Taylor transition with an independently expanded
coefficient at each order. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}


open Moving
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {q : ℕ} {hq : q ≤ n+1}
  {W Z : Point n Y → ℂ} {D E : Tree n Y q} {g : Y → ℂ}

variable {o : Prop} {s : ℝ}


variable {P} {H : ℕ → Point n Y → ℂ}

theorem supports_taylor (hw : P.FreeRow i W) (hr : P.Valid i W) (hz : (P.book i).Positive J (L.proper bg) Z)
    (hv : P.TaylorStep i W Z H) (hl : o → P.Converges i W g)
    (hc : ∀ j, P.Supports (H j) i.isLt.le (j=0 ∧ o) g) : P.Supports W i.isLt o g := by
  obtain ⟨D,hd,hδ,h₀⟩ := P.produces_positive hz
  choose G hG hg using hc
  have hE : D.increment.root = D.root := by
    change D.root-(D.next 0).root = _
    rw [h₀,Tree.zero_root,sub_zero]
  let Q := D.unary G
  have hQ : Tree.Local Q := D.local_unary G hδ
  let F' := hQ.collect W
  have he : F'.next 0=G 0 := Tree.unary_zero hδ
  refine ⟨F',⟨fun _ _ => rfl,?_,?_,hr.parent,
    fun M hs => FreezingOnTree.collect hQ (hw M hs) (fun j t =>
      FreezingOnTree.mixed_children (D := fun _ : Unit => D) (fun _ => hd.freezing M hs) ((hG j).freezing M hs) _ t),?_,?_⟩,?_⟩
  · exact hQ.legal_collect (fun j => Tree.legal_mixed (fun _ => D) (fun _ => hd.legal) (hG j).legal _)
  · have hU (j) : L.SideTree bg J (Q j) i.isLt :=
      SideTree.mixed (fun _ => hd.side) (fun _ => hd.legal) (hG j).side (hG j).legal ((hG j).parent i.isLt) _
    refine SideTree.collect hQ (fun j => Tree.legal_mixed (fun _ => D) (fun _ => hd.legal) (hG j).legal _) hU ?_
    intro K hk hc d
    obtain ⟨a,ha,hgap⟩ := Tree.exists_gap (fun _ : Unit => D) (fun _ => hδ)
    have hZ : Expansion.Estimate (L.sideFilter bg K i) (height i) Z (a/2) := by
      have hw := ((hd.side.1 K hk hc).increment (hd.legal.restrict hk)).gap (hgap ()) (half_lt_self ha)
      rw [hE] at hw
      exact hw.mono ((L.side_proper bg K i).mono fun _ hx => by rw [hd.value hx])
    obtain ⟨C,hC⟩ := hZ
    obtain ⟨k,hk'⟩ := hC
    obtain ⟨N,hN,hb⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually_gt_atTop d).and
      ((tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos (half_pos ha))).eventually_ge_atTop (d+1+1))).exists
    refine ⟨Finset.range N,fun j hj => D.unary_range G ha (hgap ()) hN ((hQ.mem_index _ _).mp hj),?_⟩
    refine side_margin k (lt_add_one d) ?_
    filter_upwards [P.safeBook,hk'] with A hs he β m _ B U p T ord V h
    have ho := h.mono hk
    have hz : Expansion.Estimate (T.flank i k) (T.re i) (T.eval ord Z) (a/2) := ⟨C,he T h⟩
    have hh := T.flank_border i k
    refine (hv T ho hs hh _ (half_pos ha) hz (d+1) N hb).mono ?_
    filter_upwards [ho.proper.filter_mono (hh.zone.trans (T.zone_le (Fin.zero_le i) 0))] with x hx
    have heq (j) : (Q j).root (T.point ord x) = (T.eval ord (H j)*(T.eval ord Z)^j) x := by
      rw [show Q j = D.unary G j from rfl,Tree.unary_root,hE,(hG j).value hx,hd.value hx]
      rfl
    simp only [eval,Pi.sub_apply,Finset.sum_apply,heq,le_refl]
  · intro A hs β m _ B U p T ord K ho
    have hR := (hd.fits _ hs T ho).rows hd.legal
    have hU (j) : T.Rows J ord (Q j) i.isLt :=
      Rows.mixed (fun _ => hR) (hG j).legal ((hG j).fits _ hs T ho) ho.subset ho.band _
    refine (Rows.collect hQ hU ?_).fits (hr T ho hs).1
    intro d ε hε
    obtain ⟨a,ha,hgap⟩ := Tree.exists_gap (fun _ : Unit => D) (fun _ => hδ)
    let u := T.points 0 (T.collar i ε)
    have hh := (T.collar_zone i 0 hε).trans (T.zone_le (Fin.zero_le i) 0)
    have hZ : Expansion.Estimate u (T.re i) (T.eval ord Z) (a/2) := by
      have hw := (hR.increment ho.subset ho.band).gap (hgap ()) (half_lt_self ha) hε
      rw [hE] at hw
      exact hw.mono (((hd.eval_eq ho).filter_mono hh).mono fun _ he => by rw [he])
    obtain ⟨N,hN,hb⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually_gt_atTop d).and
      ((tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos (half_pos ha))).eventually_ge_atTop (d+1))).exists
    have hv := hv T ho hs (T.collar_border i hε) _ (half_pos ha) hZ d N hb
    refine ⟨Finset.range N,fun k hk => D.unary_range G ha (hgap ()) hN ((hQ.mem_index _ _).mp hk),hv.mono ?_⟩
    filter_upwards [ho.proper.filter_mono hh] with x hx
    have heq (j) : T.eval ord (Q j).root x = (T.eval ord (H j)*(T.eval ord Z)^j) x := by
      rw [eval,show Q j = D.unary G j from rfl,Tree.unary_root,hE,(hG j).value hx,hd.value hx]
      rfl
    simp only [Pi.sub_apply,Finset.sum_apply,heq,le_refl]
  · intro A hs β m _ B U p T ord K ho
    refine ⟨(hr T ho hs).2.1,fun t => T.joint_sum _ (fun j _ => ?_)⟩
    exact T.joint_mixed (D := fun _ : Unit => D) (fun _ => (hd.joint _ hs T ho).2) ((hG j).joint _ hs T ho) _ t
  intro ho
  have hc := hg 0 ⟨rfl,ho⟩
  have hs : P.Centered (F'.next 0) i.isLt.le g := he.symm ▸ hc
  exact hs.step (Tree.unary_clean hδ hc.clean) (hl ho)

end SmallSlope
end Hilbert16.Flags.Layout

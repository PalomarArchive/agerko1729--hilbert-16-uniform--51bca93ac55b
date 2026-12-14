module

public import Hilbert16.Transfer.Relative.Fixed

@[expose] public section

/-! Shifted analytic coefficients of increasing initial
orders can be collected into a single centered tree. -/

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


variable {H : ℕ → Point n Y → ℂ} {d : Fin (n+1) → ℝ}

def Shifted (i : Fin (n+1)) (d : Fin (n+1) → ℝ) (H : ℕ → Point n Y → ℂ) (g : Y → ℂ) :=
  ∀ j : ℕ, ∃ U a, (P.book i).Plain J (L.proper bg) U a ∧ (j=0 → a=g) ∧
    ∀ x ∈ L.proper bg, H j x = Catalogue.word i (exponent i ((j:ℝ) • d)) x * U x

variable {P}

lemma Shifted.exists_tree (hh : P.Shifted i d H g) (j : ℕ) :
    ∃ D : Tree n Y (i.val+1), P.Works (H j) D i.isLt ∧
      (j:ℝ)*d i ∈ lowerBounds D.support.set ∧ (j=0 → 0 ∈ D.support.set ∧ P.Centered D i.isLt g) := by
  obtain ⟨U,a,⟨f,ha,hc,hf⟩,he,hj⟩ := hh j
  let v := exponent i ((j:ℝ) • d)
  let Q := (P.book i).gen (fun _ : Unit => v)
  let D := Tree.generated i.isLt Q (fun _ => f)
  have hv : Exponent.head v = j*d i := by simp only [v,exponent_head,Pi.smul_apply,smul_eq_mul]
  refine ⟨D,P.works_read _ (fun y hy _ => ha _ hy) ?_,?_,?_⟩
  · intro x hx
    simpa [hf x hx,v] using hj x hx
  · rintro _ ⟨p,rfl⟩
    rw [← hv]
    exact Q.level_le p
  intro hz
  have hw : v=0 := by simp [v,hz,exponent]; rfl
  have hm : 0 ∈ range Q.level := by
    refine ⟨((),[]),?_⟩
    simp [Generators.level,Generators.index,Generators.advance,Generators.front,show Q.shift ()=0 from hw]
  have hr := center_generated (L := L) (bg := bg) i.isLt Q () (fun _ => Subsingleton.elim _ _)
    (show Q.shift ()=0 from hw) (F := fun _ => f) hc (fun _ hy _ => ha _ hy)
  exact ⟨hm,hr.1,hr.2.1.trans (he hz),fun A hs => hr.2.2 _ hs.1.1.1 (P.book_safe hs i)⟩

theorem supports_collect (hw : P.FreeRow i W) (hv : P.Valid i W) (hl : o → P.Converges i W g)
    (ha : 0 < d i) (he : P.Collected i W H) (hf : P.Shifted i d H g) : P.Supports W i.isLt o g := by
  choose G hG hg hc using hf.exists_tree
  have hsmall (z : ℝ) {N k : ℕ} (hN : z < N*d i) (hk : ∃ t ∈ (G k).support.set, t ≤ z) : k ∈ Finset.range N := by
    obtain ⟨t,ht,he⟩ := hk
    exact Finset.mem_range.mpr (Nat.cast_lt.mp (lt_of_mul_lt_mul_right ((hg k ht).trans_lt (he.trans_lt hN)) ha.le))
  have hQ : Tree.Local G := by
    refine ⟨fun z => ?_⟩
    obtain ⟨N,hN⟩ := exists_nat_gt (z/d i)
    exact (Finset.range N).finite_toSet.subset fun k hk => hsmall _ ((div_lt_iff₀ ha).mp hN) hk
  let D := hQ.collect W
  have h₀ : D.next 0=(G 0).next 0 := by
    have hh : hQ.index 0 = {0} := by
      ext k
      rw [hQ.mem_index,Finset.mem_singleton]
      constructor
      · intro hk
        have ht := Finset.mem_range.mp (hsmall _ (N := 1) (by simpa using ha) hk)
        omega
      rintro rfl; exact ⟨0,(hc 0 rfl).1,le_rfl⟩
    change Tree.sum (hQ.index 0) (fun k => (G k).next 0) = _
    rw [hh,Tree.sum_singleton]
  refine ⟨D,⟨fun _ _ => rfl,hQ.legal_collect (fun k => (hG k).legal),?_,hv.parent,
    fun M hs => FreezingOnTree.collect hQ (hw M hs) (fun j => ((hG j).freezing M hs).2),?_,?_⟩,?_⟩
  · refine SideTree.collect hQ (fun k => (hG k).legal) (fun k => (hG k).side) ?_
    intro K hk _ z
    obtain ⟨N,hN,hu⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually_gt_atTop z).and
      (he.1 z)).exists
    obtain ⟨C,hC⟩ := hu
    refine ⟨Finset.range N,fun k hk => hsmall _ hN ((hQ.mem_index _ _).mp hk),C,?_⟩
    filter_upwards [L.side_proper bg K i,hC.filter_mono (L.side_mono bg J i hk)] with x hx he
    simp only [Pi.sub_apply,Finset.sum_apply,(hG _).value hx] at *
    exact he
  · intro A hs β m _ B U p T ord K h
    refine T.fits_collect_row hQ (fun j => (hG j).legal) (fun j => (hG j).fits _ hs T h) (hv T h hs).1 ?_
    intro z ε hε
    obtain ⟨N,hN,he⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually_gt_atTop z).and
      (he.2 T h hs ε hε z)).exists
    refine ⟨Finset.range N,fun k hk => hsmall _ hN ((hQ.mem_index _ _).mp hk),he.mono ?_⟩
    filter_upwards [h.proper.filter_mono ((T.collar_zone i 0 hε).trans (T.zone_le (Fin.zero_le i) 0))] with x hx
    simp only [Pi.sub_apply,Finset.sum_apply,eval,(hG _).value hx,le_refl]
  · intro A hs β m _ B U p T ord K h
    exact T.joint_collect_row hQ (hv T h hs).2.1 (fun j => (hG j).joint _ hs T h)
  intro ho
  have hm := (hc 0 rfl).2
  have hc' : P.Centered (D.next 0) i.isLt.le g := by
    rw [h₀]
    exact ⟨hm.clean.2,hm.eq,fun A hs _ _ _ _ _ _ T _ _ h => (hm.limit A hs T h).2⟩
  refine hc'.step ⟨?_,hc'.clean⟩ (hl ho)
  intro z hz
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  exact (mul_nonneg (Nat.cast_nonneg k) ha.le).trans (hg k hk)

end SmallSlope
end Hilbert16.Flags.Layout

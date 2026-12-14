module

public import Hilbert16.Interior.PoleDecisions
public import Hilbert16.Interior.Cuts

@[expose] public section

/-! # A disjoint, compactly presented initial partition -/

noncomputable section
open Set Metric
namespace Hilbert16.Interior.Poles.Initial
open Base Scalar Projection _root_.Hilbert16.Geometry Dulac

variable {m : ℕ} {ε : ℝ} (W : Initial m ε)

structure Row (W : Initial m ε) where
  gap : Fin (W.book.bound+1)
  index : Fin W.book.size
  degree : Fin (m+1)
  ray : Ray m
  mode : Mode m W.centers
  deriving Fintype

def interval (j : Row W) (p : Connector.Data m) := Cuts.gap (W.book.cuts p) j.gap

def ready (j : Row W) (p : Connector.Data m) :=
  ∃ B : Slice p (W.interval j p) (W.book.code j.index), B.degree = j.degree

def row (j : Row W) (p : Connector.Data m) (z : Plane) :=
  (W.ready j p ∧ z.1 ∈ W.interval j p) ∧ W.candidate (W.book.code j.index) j.ray j.degree j.mode p z

def square (_ : Connector.Data m) : Set Plane := ball 0 1

theorem encoded_square : Encoded (square (m := m)) := by
  have h := Known.ident (Encoded.univ (α := Connector.Data m) (E := Plane))
  have c := Known.const h.domain (1:ℝ)
  have he := ((h.fst.abs.lt c).and (h.snd.abs.lt c)).yes
  convert he using 1
  ext a x
  simp [square,whereAt,Prod.norm_def]

theorem decision (j : Row W) : Decision square (W.row j) := by
  have h := encoded_square (m := m)
  have hI := (Known.ident h).fst.interval (W.interval j) (fun _ => Cuts.open_gap _ _) (fun _ => Cuts.connected_gap _ _)
  have hg := (Decision.parameter h (W.ready j)).and hI
  refine hg.nest (W.decide_candidate (W.book.code j.index) j.ray id hg.yes ?_ j.degree j.mode)
  rintro a z ⟨_,⟨B,_⟩,hz⟩
  exact B.region hz

def cell (j : Option (Row W)) := whereAt square (Selection.first W.row j)

theorem presented : Presented (fun z : Option (Row W) × Connector.Data m => W.cell z.1 z.2) :=
  Selection.presented W.row encoded_square W.decision (isCompact_closedBall (0:Plane) 1)
    (fun _ => ball_subset_closedBall)

theorem partition (p : Connector.Data m) {z : Plane} (hz : z ∈ square p) :
    ∃! j, z ∈ W.cell j p := by
  obtain ⟨i,hi,hu⟩ := Selection.unique W.row p z
  exact ⟨i,⟨hz,hi⟩,fun k h => hu k h.2⟩

theorem disjoint (p : Connector.Data m) {i j : Option (Row W)} (h : i ≠ j) :
    Disjoint (W.cell i p) (W.cell j p) := by
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  exact h ((W.partition p hi.1).unique hi hj)

variable {p : Connector.Data m} {z : Plane}

theorem exists_row (hp : ¬ Vertical p.1) (hz : z.1 ∉ W.book.cuts p) : ∃ j, W.row j p z := by
  obtain ⟨j,hj⟩ := Cuts.find _ (W.book.card p) hz
  obtain ⟨i,⟨B⟩⟩ := W.book.supply p hp _ (Cuts.open_gap _ _) (Cuts.connected_gap _ _) ⟨_,hj⟩
    (fun _ h => h.1)
  obtain ⟨r,l,h⟩ := W.classify B (y := z.2) hj
  exact ⟨⟨j,i,B.degree,r,l⟩,⟨⟨B,rfl⟩,hj⟩,(W.candidate_iff _ _ B l _ hj).mpr h⟩

theorem missing (hp : ¬ Vertical p.1) (hz : z ∈ W.cell none p) : z.1 ∈ W.book.cuts p := by
  by_contra h
  obtain ⟨j,hj⟩ := W.exists_row hp h
  exact hz.2 j hj

theorem row_slice (j : Row W) (hp : (W.cell (some j) p).Nonempty) :
    ∃ B : Slice p (W.interval j p) (W.book.code j.index), B.degree = j.degree ∧
      ∀ z ∈ W.cell (some j) p, z.1 ∈ W.interval j p ∧
        let u := j.ray.offset (B.roots z.1) z.2
        B.isNearest j.ray z.1 u ∧ W.fits B j.ray z.1 u j.mode := by
  obtain ⟨_,hz⟩ := hp
  obtain ⟨B,hB⟩ := hz.2.1.1.1
  refine ⟨B,hB,fun x hx => ?_⟩
  have h := hx.2.1.1.2
  refine ⟨h,(W.candidate_iff _ _ B _ _ h).mp ?_⟩
  rw [hB]
  exact hx.2.1.2

end Hilbert16.Interior.Poles.Initial

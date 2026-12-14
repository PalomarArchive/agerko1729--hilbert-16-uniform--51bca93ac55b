module

public import Hilbert16.Insertion.Insert

@[expose] public section

/-! For a zero terminal test no comparison of scales is needed. -/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Reexpansion

abbrev independent (B : Box) (L : HitFloor) : Box where
  X := B.X × ℝ
  Y := B.Y
  free := B.free ×ˢ atTop
  x := fun i => (B.x i,clock L i)
  y := B.y
  b := B.b
  hx := B.hx.prodMk (time L)
  hy := B.hy

variable (B : Box) (L : HitFloor)

def oneScale : Scales (independent B L) 1 where
  Z := fun _ q => q.1.2
  grows := fun _ _ => tendsto_snd.comp tendsto_fst
  separated := fun _ i j h => (by omega)

abbrev simpleChart : Chart := ⟨independent B L,1,oneScale B L⟩

def raw : Insert B L (simpleChart B L) where
  σ := id
  inc := strictMono_id
  dim := Nat.le_succ _
  old := External.input B
  width := fun q => Real.exp (-q.1.2)
  hit := by
    filter_upwards [L.pos] with i hi
    refine ⟨rfl,?_⟩
    change Real.exp (-clock L i) = L.r i
    rw [clock,neg_neg,Real.exp_log hi]
  cont := Eventually.of_forall fun _ => ⟨(External.input_cont B).continuousAt,continuousAt_fst.snd.neg.rexp⟩
  unique := by
    refine Eventually.of_forall fun _ => Eventually.of_forall fun z hu hw => ?_
    have hh := neg_injective (Real.exp_injective hw)
    exact (External.both _ _).symm.trans ((congrArg₂ (External.pair B) hu hh).trans (External.both _ _))
  fixed := Eventually.of_forall fun _ => rfl
  ordinary := tendsto_snd
  mono := by
    let a : Flags.Exponent 1 := toLex (fun _ => 1)
    have h : (oneScale B L).monomial a = (fun q => Real.exp (-q.1.2)) := by
      funext q
      simp [Scales.monomial,Scales.charge,a,oneScale]
    rw [← h]
    exact ⟨a,(simpleChart B L).basic a⟩
  pos := Eventually.of_forall fun _ => Real.exp_pos _

theorem placeable_zero : Placeable B L 0 := ⟨simpleChart B L,raw B L,Or.inl rfl⟩

end Hilbert16.Insertion

module

public import Hilbert16.Transfer.Slopes.Margin

@[expose] public section

/-! Partial clock ratios use fixed subsets of the relative
monomials. They are uniformly separated from every pole. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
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


def Prepared (A : ℝ) := P.Safe A ∧ L.GapBuffer A ∧ ∀ j, Buffers A (L.coeff j)
lemma prepared : ∀ᶠ A in atTop, P.Prepared A :=
  P.safe.and (L.gapBuffer.and (eventually_all.mpr fun j => eventually_buffers (L.coeff j)))

def unitAt (i : Fin (n+1)) := P.E.partialUnit P.s P.σ i / P.D.partialUnit r P.ρ i
def slopeAt (t i : Fin (n+1)) := P.spinRate t (P.unitAt i)

variable {P} (ht : P.Saturated t)
include ht

omit [m.NeBot] in
lemma Saturated.child_lt : L.child r < max P.s t := by
  by_contra! h
  have hs := (L.head_child P.dep).2 _ ((L.child_lt P.dep).trans_le ((le_max_left _ _).trans h))
  have hu := (L.head_child ht.dep).2 _ ((L.child_lt ht.dep).trans_le ((le_max_right _ _).trans h))
  have he := congrFun ht.split (L.child r)
  rw [Pi.sub_apply,hu,hs,sub_zero] at he
  exact (L.coeff_pos V.dep).ne' he

variable (h : T.Inputs bg J K ord) (hs : P.Prepared A)
include h

omit [m.NeBot] in
lemma Saturated.slopeAt_eq [l.NeBot] (hi : L.child r ≤ i) :
    T.eval ord (P.slopeAt t i) =ᶠ[T.points 0 (T.zone 0)] T.eval ord P.slope := by
  have he : T.eval ord (P.slopeAt t i) = T.eval ord (P.spinRate t P.unit) := by
    funext x
    let w := T.point ord x
    have hy (j) : w.1 j ≠ 0 := Complex.exp_ne_zero _
    have hc := (L.head_difference V.dep P.dep P.lt).1.trans hi
    change P.unitAt i w * _ / _ = P.unit w * _ / _
    rw [unitAt,Pi.div_apply,P.E.complete P.dep P.lt.le hc _ (hy _),P.D.complete V.dep le_rfl hi _ (hy _)]
    rfl
  rw [he]
  exact ht.equal h

include hs

lemma Saturated.unitAt {k : Fin (n+1)} (hi : i < r) (hk : k ≤ i) :
    PhaseLimit (T.points 0 (T.annulus i)) (T.breadth t) (T.eval ord (P.unitAt k)) (P.σ/P.ρ) := by
  have he := ht.partialUnit h hi hs.1.1 hs.2.1 hk P.E P.σ P.dep le_rfl P.lt.le (hs.2.2 _)
  have hd := ht.partialUnit h hi hs.1.1 hs.2.1 hk P.D P.ρ V.dep P.lt.le le_rfl (hs.2.2 _)
  exact he.div hd P.rate.ne'

end SmallSlope
end Hilbert16.Flags.Layout

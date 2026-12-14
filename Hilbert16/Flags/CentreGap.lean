module

public import Hilbert16.Flags.SpanSamples

@[expose] public section

/-! Positive exponential gaps at the sides of every
uncharged pivot row. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Transfer.Tree
open Flags Layout
variable {Y : Type} {n : ℕ} (D : Tree n Y (n+1)) (i : Fin (n+1))

def centerGap := D.centerRow i - if i = 0 then D.centerValue ∘ Prod.snd else D.centerRow (prev i)

lemma centerRow_last : D.centerRow (Fin.last n) = D.root := by
  simp only [centerRow,Fin.val_last,Nat.sub_self,List.replicate_zero,rows]

lemma row_prev (hi : i ≠ 0) : D.rows (List.replicate (n-i.val) 0 ++ [0]) = D.centerRow (prev i) := by
  have hu := i.isLt
  have hv : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
  have he : n - (prev i).val = (n-i.val)+1 := by change n-(i.val-1) = _;omega
  rw [centerRow,he,List.replicate_add,List.replicate_one]

end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout
open Transfer Expansion Metric Complexify
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)}
  {y : Y} {ord : β × ℂ → Y}

def FlankGaps (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : Y) (D : Tree n Y (n+1)) (A : ℝ) :=
  ∃ J ∈ 𝓝 y,∃ k,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∀ i,Decays (T.flank i k) (T.re i) (T.eval ord (D.centerGap i))

theorem Development.flank_gaps [IsScalarTower ℝ ℂ Y] [ProperSpace Y]
    (h : L.Development bg J D) (hc : D.Cleared J 0) (hj : J ∈ 𝓝 y) :
    ∀ᶠ A in atTop,L.FlankGaps bg y D A := by
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hj
  let K := closedBall y r
  let E := D.eraseAt le_rfl 0
  have hK := h.restrict hh
  have hE : L.Development bg K E := hK.plus (Development.atom _ ((hK.legal.analytic_array _).neg))
  have h₀ : EqOn E.centerValue 0 K := by rw [Tree.center_array,Tree.eraseAt_coeff];exact fun _ _ => rfl
  have hv : E.Cleared K 0 := (hc.mono hh).erase le_rfl
  obtain ⟨k,hk⟩ := (hE.trim hv).side.center_fits hE.legal hv h₀ (isCompact_closedBall _ _)
  filter_upwards [hk] with A hk
  refine ⟨K,closedBall_mem_nhds _ hr,k,fun {β m} _ {B U p} T {ord O} hi i => ?_⟩
  let R := T.bands ord K E
  have hm := T.match_bands E K ord
  have hd := hk T hi hm i (Fin.le_last i)
  change T.FastTail R i k (List.replicate (n-i.val) 0) (Moving.raw R (List.replicate (n-i.val) 0)) at hd
  have hr (u : List ℝ) : Moving.raw R u = T.eval ord (E.rows u) := hm.rows u
  rw [Moving.FastTail,Moving.child,hr,hr] at hd
  change Decays _ _ (if i = 0 then T.eval ord (E.centerRow i)
    else T.eval ord (E.centerRow i)-T.eval ord (E.rows (List.replicate (n-i.val) 0 ++ [0]))) at hd
  by_cases he : i = 0
  · rw [ite_eq_left he,show E = _ from rfl,Tree.erase_centerRow] at hd
    simpa only [Tree.centerGap,ite_eq_left he] using hd
  rw [ite_eq_right he,E.row_prev i he,show E = _ from rfl,Tree.erase_centerRow,Tree.erase_centerRow] at hd
  have ht : T.eval ord (D.centerGap i) = T.eval ord (D.centerRow i-D.centerValue ∘ Prod.snd)-
      T.eval ord (D.centerRow (prev i)-D.centerValue ∘ Prod.snd) := by
    rw [Tree.centerGap,ite_eq_right he]
    funext x
    simp only [Moving.eval,Pi.sub_apply]
    abel
  rw [ht];exact hd

theorem LocalResolved.flank_gaps [IsScalarTower ℝ ℂ Y] [ProperSpace Y] (h : L.LocalResolved bg y D) :
    ∀ᶠ A in atTop,L.FlankGaps bg y D A := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨_,he⟩ := h.clean.first_zero h.signed.legal
  exact h.signed.flank_gaps he.cleared hj

end Hilbert16.Flags.Layout




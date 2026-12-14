module

public import Hilbert16.Transfer.Slopes.Damping

@[expose] public section

/-! The released meromorphic coefficients on bands
between the slow and slope scales. -/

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


open Moving
variable {q : Fin (n+1)} {a b : ℕ}


variable {P} (ht : P.Saturated t) (h : T.Inputs bg J K ord) (hs : P.Prepared A)
  (hk : t ≤ i) (hi : i < r) (hq : q ≤ i)
include ht h hs hk hi hq

lemma Saturated.pieceMargin : ∀ᶠ x in T.points 0 (T.annulus i),
    P.R.Margin (T.eval ord (P.slopeAt t q) x) (T.breadth t x) := ht.margin h hk hi (ht.unitAt h hs hi hq)

lemma Saturated.pieceRegion : ∀ᶠ x in T.points 0 (T.annulus i),
    let c := T.eval ord (P.slopeAt t q) x
    let δ := P.slit T ord t (P.unitAt q) x
    P.R.Good c ∧ 0 < δ ∧ δ < |c.im| := by
  filter_upwards [ht.pieceMargin h hs hk hi hq] with x hx
  have hd := hx.disc (d := T.eval ord (P.slopeAt t q) x) (by rw [sub_self,norm_zero]; exact (mul_pos two_pos hx.positive).le)
  exact ⟨hd.1,hx.positive,hd.2.1⟩

lemma Saturated.pieceHol (a b j : ℕ) : T.AnnularHol ord i (P.pieceAt t q a b j) := by
  have hu := ht.slope_hol h hs hi ((L.child_lt ht.dep).le.trans hk) hq
  filter_upwards [hu,ht.pieceRegion h hs hk hi hq,(h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)]
    with x hu hx hy
  exact (P.admits.piece_hol hx.1 (abs_pos.mp (hx.2.1.trans hx.2.2)) (h.subset hy) a b j).comp_of_eq
    (hu.prod analyticAt_snd) rfl

lemma Saturated.budget_small (a j : ℕ) :
    T.PoleSmall i (fun x => P.admits.budgetPole a j (P.slit T ord t (P.unitAt q) x)) :=
  (ht.factor_small h hk hi (ht.unitAt h hs hi hq) (P.admits.count a)).mul
    ((ht.scale_small h hk hi (ht.unitAt h hs hi hq) (P.admits.count a)).pow (P.admits.count j))

lemma Saturated.pieceGrowth (a b j : ℕ) : T.PoleSmall i (fun x => ‖T.eval ord (P.pieceAt t q a b j) x‖) := by
  refine (ht.budget_small h hs hk hi hq a j).mono ?_
  filter_upwards [ht.pieceRegion h hs hk hi hq,(h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)]
    with x hx hy
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (P.admits.fixed_bound hx.1 hx.2.1 hx.2.2.le (h.subset hy) a b j).trans (le_abs_self _)

theorem Saturated.pieceRegular (a b j : ℕ) : T.RowRegular i (T.eval ord (P.pieceAt t q a b j)) :=
  (ht.pieceHol h hs hk hi hq a b j).regular h.band (hi.trans_le (Fin.le_last _))
    ((ht.pieceGrowth h hs hk hi hq a b j).growth (.of_forall fun _ => le_rfl))

theorem Saturated.pieceLimit {l' : Filter (β × ℂ)} (hl : l' ≤ T.points 0 (T.annulus i))
    {y : Y} (hy : y ∈ K) (ho : Tendsto ord l' (𝓝 y)) :
    Tendsto (T.eval ord (P.pieceAt t q 0 0 0)) l' (𝓝 (F.zeroth y)) := by
  have hp := ht.pieceRegion h hs hk hi hq
  have hc := spin_small h hk (ht.unitAt h hs hi hq)
  have he := P.admits.origin_limit (h.subset hy) ho (hc.mono_left hl) ((hp.filter_mono hl).mono fun _ hx => hx.1)
  refine he.congr' (.of_forall fun x => ?_)
  simp [eval,pieceAt,Cluster.Family.Small.piece,Grid.charge,Prod.mk_zero_zero,slopeAt,Moving.point]

end SmallSlope
end Hilbert16.Flags.Layout

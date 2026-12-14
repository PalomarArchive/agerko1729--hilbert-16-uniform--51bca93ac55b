module

public import Hilbert16.Transfer.Slopes.AnnularHol

@[expose] public section

/-! Holomorphy in the path coordinate and free parameters. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t v j : Fin (n+1)}


variable (h : T.Inputs bg J K ord)
include h
namespace View.Clock
variable (D : V.Clock) {q : Fin (n+1)}

lemma partial_hol (hv : L.dep v) (hr : v ≤ r) (hq : q ≤ i) (ρ : ℝ) :
    T.AnnularHol ord i (D.partialUnit v ρ q) := by
  have hb (j) (hj : j ∈ D.keep v q) : T.AnnularHol ord i (fun x => x.1 j / x.1 v) := by
    obtain ⟨hj,hc,t,ht,hc'⟩ := D.mem_keep.mp hj
    exact h.quotient_hol hv (D.dep j (hj.trans_le hr) hc) hc' (ht.trans hq)
  have ha : T.AnnularHol ord i (fun x => if L.child v ≤ q then D.a x.2/x.1 v else 0) := by
    by_cases he : L.child v ≤ q
    · simp only [ite_eq_left he]
      filter_upwards [h.ord_hol D.analytic,h.scale_hol hv (he.trans hq)] with x hx hz
      exact hx.div hz (Complex.exp_ne_zero _)
    simp only [ite_eq_right he]
    exact .of_forall fun _ => analyticAt_const
  filter_upwards [ha,(eventually_all_finset _).mpr hb] with x hx hb
  exact analyticAt_const.add ((Finset.analyticAt_fun_sum _ (fun j hj => analyticAt_const.mul (hb j hj))).add hx)

lemma high_joint (hv : v ≤ i) (ρ : ℝ) : T.AnnularHol ord i (D.high v ρ) := by
  filter_upwards [h.ord_hol D.analytic,Moving.path_hol (T := T) (ord := ord) hv,
    (eventually_all_finset (Finset.Iio v)).mpr (fun j hj =>
      Moving.path_hol (T := T) (ord := ord) ((Finset.mem_Iio.mp hj).le.trans hv))] with x ha hv hs
  exact (analyticAt_const.mul hv).add ((Finset.analyticAt_fun_sum _ fun j hj => analyticAt_const.mul (hs j hj)).add ha)

end View.Clock
namespace SmallSlope

variable {P : SmallSlope V F} (ht : P.Saturated t) (hs : P.Prepared A) (hi : i < r) {q : Fin (n+1)}
include ht hs hi

lemma Saturated.unit_hol (hq : q ≤ i) : T.AnnularHol ord i (P.unitAt q) := by
  have he := ht.partialUnit h hi hs.1.1 hs.2.1 hq P.D P.ρ V.dep P.lt.le le_rfl (hs.2.2 _)
  filter_upwards [P.E.partial_hol h P.dep P.lt.le hq P.σ,P.D.partial_hol h V.dep le_rfl hq P.ρ,
    he.value.eventually_ne (by simp [P.rate.ne'] : (P.ρ:ℂ) ≠ 0)] with x he hd hv
  exact he.div hd hv

theorem Saturated.slope_hol (hk : L.child t ≤ i) (hq : q ≤ i) : T.AnnularHol ord i (P.slopeAt t q) := by
  filter_upwards [ht.unit_hol h hs hi hq,h.ord_hol (P.shift_hol t),h.scale_hol ht.dep hk] with x hu he hz
  exact (hu.mul he.cexp).div hz (Complex.exp_ne_zero _)

end SmallSlope
end Hilbert16.Flags.Layout

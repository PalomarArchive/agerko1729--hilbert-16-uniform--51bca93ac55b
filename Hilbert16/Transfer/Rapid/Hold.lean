module

public import Hilbert16.Transfer.Rapid.Sector
public import Hilbert16.Transfer.Rapid.Bill
public import Hilbert16.Transfer.Release.Certified

@[expose] public section

/-! Rapid packets are summable on angular disks of intermediate
bands and also on the leading collar and flank. -/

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
variable {q : Fin (n+1)} {a b : ℕ}

open Cluster.Rapid
variable {I' : Type*} {M' : Cluster.Letters I'} {F' : Cluster.Family M' J}
  {C D : ℝ}
variable {P} (S : Scheme F' P.R.ω) (ht : P.Saturated t) (h : T.Inputs bg J K ord)
  (hs : P.Prepared A) (hk : t ≤ i) (hi : i < r) (hv : P.s ≤ i) (hq : q ≤ i)


include S ht h hs hk hi hv hq
theorem Saturated.rapid_disk (a : ℕ) : ∀ᶠ x in T.points 0 (T.annulus i),
    ∀ d : ℂ, ‖d - T.eval ord (P.slopeAt t q) x‖ ≤ 2*Grid.width (T.breadth t x) (T.eval ord (P.slopeAt t q) x) →
      S.Reserve (T.breadth t x/128) a d⁻¹ (T.eval ord P.W x) := by
  have hl := (T.annulus_zone i 0).trans (T.zone_le hv 0)
  filter_upwards [ht.pieceMargin h hs hk hi hq,ht.afford h hs hi hv (S.bill_pos a),
    (slow_large h hs hv).eventually_gt_atTop 1,((slow_large h hs hv).const_mul_atTop P.R.pos).eventually_ge_atTop 32,
    (P.slow_mod h hs.1).filter_mono hl,(P.slow_poly h hs.1 (32/P.R.ω) 1).filter_mono hl]
    with x hc hb hz hw hu hn d hd
  refine S.paid hc hb hz hw (hu.trans (Real.exp_le_exp.mpr ?_)) hd
  rw [pow_one,div_mul_eq_mul_div,div_lt_iff₀ P.R.pos] at hn
  linarith

lemma Saturated.rapid_reserve (a : ℕ) : ∀ᶠ x in T.points 0 (T.annulus i),
    S.Reserve (T.breadth t x/128) a (T.eval ord (P.slopeAt t q) x)⁻¹ (T.eval ord P.W x) := by
  filter_upwards [ht.rapid_disk S h hs hk hi hv hq a,ht.pieceMargin h hs hk hi hq] with x he hc
  exact he _ (by rw [sub_self,norm_zero]; exact mul_nonneg zero_le_two hc.positive.le)

omit S ht h hs hk hi hv hq
lemma border_child {edge : Filter (β × ℂ)} (he : T.Border i edge) : edge ≤ T.points 0 (T.annulus (prev i)) := by
  have hl := he.zone.trans (T.zone_le (show prev i ≤ i from Nat.sub_le _ _) 0)
  refine le_inf (hl.trans inf_le_left) (le_principal_iff.mpr ?_)
  filter_upwards [(T.here _ _).filter_mono hl,he.broad] with x hx hb
  refine ⟨⟨hx.1,fun j hj => hb.trans ((T.D x.1).breadth_mono ((T.back _ _).le.trans hx.2) ?_)⟩,hx.2⟩
  change i.val-1 < j.val at hj
  omega

include S ht h hs
lemma Saturated.rapid_border [l.NeBot] {edge : Filter (β × ℂ)} (he : T.Border r edge) (a : ℕ) :
    ∀ᶠ x in edge, S.Reserve (T.breadth t x/128) a (T.eval ord P.slope x)⁻¹ (T.eval ord P.W x) := by
  have hf := ht.rapid_reserve S h hs (le_prev ht.lt) (prev_lt V.nonzero) (le_prev P.lt)
    (le_prev (ht.final_lt.trans (max_lt ht.lt P.lt))) a
  filter_upwards [hf.filter_mono (border_child he),
    (ht.slopeAt_eq h ht.full_unit).filter_mono (he.zone.trans (T.zone_le (Fin.zero_le r) 0))] with x hx hv
  rwa [hv] at hx

end SmallSlope
end Hilbert16.Flags.Layout

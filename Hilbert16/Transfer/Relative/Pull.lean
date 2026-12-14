module

public import Hilbert16.Transfer.Relative.Taylor

@[expose] public section

/-! Pulling a normalized pole back by a partial unit. -/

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

open Relative
variable {S : ℂ × Y → ℂ} {G : ℕ → Y → ℂ}


def pull (t q : Fin (n+1)) (S : ℂ × Y → ℂ) (x : Point n Y) := S (P.slopeAt t q x,x.2)

variable {P} (ht : P.Saturated t) (h : T.Inputs bg J K ord) (hs : P.Prepared A)
  (hk : t ≤ i) (hi : i < r) (hq : q ≤ i) (H : Profile P.R J S G)
include ht h hs hk hi hq H

lemma Saturated.price_profile :
    T.PoleSmall i (fun x => H.C / (P.slit T ord t (P.unitAt q) x)^H.degree) := by
  have he := (PoleSmall.const H.C).mul ((ht.slit h hk hi (ht.unitAt h hs hi hq)).pow H.degree)
  refine he.mono (.of_forall fun _ => ?_)
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.inv_apply,inv_pow,div_eq_mul_inv,le_refl]

lemma Saturated.radius_profile : T.PoleSmall i (fun x => (H.radius (T.breadth t x))⁻¹) := by
  refine ((PoleSmall.const H.charge).mul (ht.slit h hk hi (ht.unitAt h hs hi hq))).mono ?_
  filter_upwards [ht.pieceMargin h hs hk hi hq] with x hx
  rw [abs_of_pos (inv_pos.mpr (H.radius_pos hx))]
  refine le_trans ?_ (le_abs_self _)
  change _ ≤ H.charge/Grid.width (T.breadth t x) (T.eval ord (P.slopeAt t q) x)
  rw [le_div_iff₀ hx.positive,inv_mul_le_iff₀ (H.radius_pos hx),mul_comm]
  exact H.charge_disk hx

lemma Saturated.disc_profile : ∀ᶠ x in T.points 0 (T.annulus i),
    Slow.Taylor.Disc (tilt S (T.eval ord (P.slopeAt t q) x,ord x)) (H.radius (T.breadth t x))
      (H.C/(P.slit T ord t (P.unitAt q) x)^H.degree) := by
  filter_upwards [ht.pieceMargin h hs hk hi hq,(h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)]
    with x hx hy
  exact H.disc hx (h.subset hy) (by rw [slopeAt,sub_self,norm_zero]; exact mul_nonneg (half_pos H.pos).le hx.positive.le)

omit h hs in
theorem Saturated.valid_profile [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] : P.Valid i (P.pull t q S) := by
  intro β m _ A B U p T ord K h hs
  have hd := ht.pieceMargin h hs.1 hk hi hq
  have hu := ht.slope_hol h hs.1 hi ((L.child_lt ht.dep).le.trans hk) hq
  have hb := (h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)
  have hc : T.AnnularHol ord i (P.pull t q S) := by
    filter_upwards [hd,hu,hb] with x hd hu hb
    exact (H.disk hd (H.at_center hd) (h.subset hb)).1.comp_of_eq (hu.prod analyticAt_snd) rfl
  have hv : T.PoleSmall i (fun x => ‖T.eval ord (P.pull t q S) x‖) := by
    refine (ht.price_profile h hs.1 hk hi hq H).mono ?_
    filter_upwards [hd,hb] with x hd hb
    rw [abs_norm]
    exact ((H.disk hd (H.at_center hd) (h.subset hb)).2).trans (le_abs_self _)
  exact ⟨hc.regular h.band (hi.trans_le (Fin.le_last _)) (hv.growth (.of_forall fun _ => le_rfl)),hc.joint,hv⟩

omit h hs hq in
theorem Saturated.taylor_profile :
    P.TaylorStep i (P.pull t i S) (P.perturb i) (fun k => P.pull t (prev i) (diff S k)) := by
  intro β m _ A B U p T ord K h hs edge he a ha hz d N hN
  have hv : prev i ≤ i := Nat.sub_le _ _
  have hf := (ht.disc_profile h hs.1 hk hi hv H).filter_mono he.annulus
  have hh := T.variable_taylor he hf (ht.radius_profile h hs.1 hk hi hv H)
    (ht.price_profile h hs.1 hk hi hv H) ha hz d N hN
  refine hh.mono ?_
  filter_upwards [(ht.perturb h hs.1 hi).filter_mono he.annulus] with x hx
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,Slow.Taylor.expand]
  change ‖_ - _‖ ≤ ‖S (_ * (1+_),_) - _‖
  rw [hx]
  exact le_rfl

end SmallSlope
end Hilbert16.Flags.Layout

module

public import Hilbert16.Transfer.Relative.Smooth

@[expose] public section

/-! Relative Taylor steps for the common truncating polynomial. -/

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

open Gevrey
variable {δ B' d : ℝ}

variable {H : ℕ → Point n Y → ℂ} {C K' : ℝ}


omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma action_zero : action G 0 = G := by
  funext j y; simp [Relative.action,Relative.weight,Slow.Taylor.term,Relative.basis]

variable {P} (ht : P.Saturated t) (hi : L.child t ≤ i) (hu : i ≤ t)
include ht hi hu

lemma Saturated.turn_large : Tendsto (T.modulus t) (T.points 0 (T.annulus i)) atTop := by
  rcases hu.lt_or_eq with hu|rfl
  · exact (T.modulus_large ht.dep hi hu 0).mono_left (T.annulus_zone _ _)
  refine tendsto_atTop_mono' _ (.of_forall fun x => ?_) ((T.re_large _ 0).mono_left (T.annulus_zone _ _))
  rw [T.modulus_eq]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

lemma Saturated.order_le (hd : 0 < δ) (hk : 0 ≤ K') (hs : K'*δ ≤ 1/4) :
    ∀ᶠ x in T.points 0 (T.annulus i), Order K' δ (T.modulus t x) :=
  (((ht.turn_large (T := T) hi hu).const_mul_atTop hd).eventually_ge_atTop 8).mono fun _ hx => ⟨hd,hk,hs,hx⟩

variable (hB : P.Window t B') (X : Column J G) (hδ : Room X.K B' δ i.val)
include hB X hδ

lemma Saturated.disc_smooth (h : T.Inputs bg J K ord) (hs : P.Prepared A) (hq : q ≤ i) :
    ∀ᶠ x in T.points 0 (T.annulus i), Slow.Taylor.Disc
      (tilt (approx (δ*T.modulus t x) G) (T.eval ord (P.slopeAt t q) x,ord x)) 1 (2*X.C) := by
  have ho := ht.order_le (T := T) hi hu hδ.pos (mul_nonneg X.base (by linarith [hB.1])) hδ.both
  filter_upwards [ho,ht.window hB h hs (hu.trans_lt ht.lt) hq,
    (h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)] with x ho hc hy
  exact X.tilt_disc hc (h.subset hy) ho

theorem Saturated.taylor_smooth :
    P.TaylorStep i (P.smoothAt t i δ G) (P.perturb i) (fun k => P.smoothAt t (prev i) δ (action G k)) := by
  intro β m _ A B U p T ord K h hs edge he a ha hz d N hN
  have hv : prev i ≤ i := Nat.sub_le _ _
  have hf := (ht.disc_smooth hi hu hB X hδ h hs.1 hv).filter_mono he.annulus
  have hh := T.variable_taylor he hf (PoleSmall.const (1:ℝ)⁻¹) (PoleSmall.const (2*X.C)) ha hz d N hN
  refine hh.mono ?_
  filter_upwards [(ht.perturb h hs.1 (hu.trans_lt ht.lt)).filter_mono he.annulus] with x hx
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,Slow.Taylor.expand,P.smooth_eq]
  change ‖_ - _‖ ≤ ‖approx _ G (_ * (1+_),_) - ∑ k ∈ Finset.range N,diff (approx _ G) k _ * _‖
  rw [hx]; simp only [approx_diff,le_refl]

end SmallSlope
end Hilbert16.Flags.Layout

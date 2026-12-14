module

public import Hilbert16.Transfer.Slopes.Size
public import Hilbert16.Transfer.Slopes.Price

@[expose] public section

/-! The slow damping pays for every fast cutoff, uniformly
on disks in the slope and on higher annular bands. -/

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


variable {P} (ht : P.Saturated t) (h : T.Inputs bg J K ord) (hs : P.Prepared A)
  {u : Point n Y → ℂ} (hk : t ≤ i) (hi : i < r)
  (hu : PhaseLimit (T.points 0 (T.annulus i)) (T.breadth t) (T.eval ord u) (P.σ/P.ρ))

include h hs
lemma slow_lower (hv : P.s ≤ i) : ∀ᶠ x in T.points 0 (T.annulus i),
    P.σ/2*T.re P.s x ≤ (T.eval ord P.W x).re :=
  ((P.E.shape h P.lt.le hs.1.1 P.slow hs.1.2.2.1).filter_mono
    ((T.annulus_zone _ _).trans (T.zone_le hv 0))).mono fun x hx => by rw [T.radial]; exact hx.lower

lemma slow_large (hv : P.s ≤ i) : Tendsto (fun x => (T.eval ord P.W x).re) (T.points 0 (T.annulus i)) atTop :=
  tendsto_atTop_mono' _ (slow_lower h hs hv)
    (((T.re_large P.s 0).mono_left ((T.annulus_zone _ _).trans (T.zone_le hv 0))).const_mul_atTop (half_pos P.slow))

include ht hi
lemma Saturated.afford (hv : P.s ≤ i) {D : ℝ} (hd : 0 ≤ D) :
    ∀ᶠ x in T.points 0 (T.annulus i), D ≤ T.breadth t x*(T.eval ord P.W x).re := by
  have hb := (T.annulus_zone i 0).trans (T.zone_le hv 0)
  have hl := (T.val_large P.s 0 (T.annulus i)).eventually (Defects.poly_exp (40*D/P.σ) 2 (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hl,(T.re_exp P.s 0).filter_mono hb,slow_lower h hs hv,ht.floor h hi,T.breadth_pos hi 0 t]
    with x hl hp hv he hu
  rw [one_div_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ P.slow] at hl
  have hz : 20*D*T.val P.s x^2 ≤ (T.eval ord P.W x).re := by
    linarith [mul_le_mul_of_nonneg_right hp P.slow.le]
  linarith only [mul_le_mul_of_nonneg_right hz hu.le,mul_le_mul_of_nonneg_left he hd]

include hk hu

theorem Saturated.reserve (hv : P.s ≤ i) (N : ℕ) : ∀ᶠ x in T.points 0 (T.annulus i),
    let c := T.eval ord (P.spinRate t u) x
    let δ := Grid.width (T.breadth t x) c
    ∀ d : ℂ, ‖d-c‖ ≤ 2*δ → P.admits.Reserve N δ d (T.eval ord P.W x) := by
  have hp := F.B.pos
  have hw : 0 ≤ P.admits.basePrice N := zero_le_one.trans P.admits.base_one
  filter_upwards [ht.margin h hk hi hu,((slow_large h hs hv).const_mul_atTop P.R.pos).eventually_ge_atTop 4,
    ht.afford h hs hi hv (D := 1024*P.admits.basePrice N/F.A) (by positivity)] with x hx hw hd
  exact fun d he => P.admits.reserve_disk hx hw hd he

end SmallSlope
end Hilbert16.Flags.Layout

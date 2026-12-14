module

public import Hilbert16.Transfer.Slopes.Reserve
public import Hilbert16.Transfer.Annular.Small

@[expose] public section

/-! The inverse Cauchy radius and every fixed residue
majorant have only a polynomial loss in the input height. -/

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

def slit (P : SmallSlope V F) (T : L.Moving m A B U p) (ord : β × ℂ → Y) (t : Fin (n+1))
    (u : Point n Y → ℂ) (x : β × ℂ) := Grid.width (T.breadth t x) (T.eval ord (P.spinRate t u) x)

include ht h hk hi hu

theorem Saturated.slit : T.PoleSmall i (P.slit T ord t u)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := spin_size h hu
  have he : T.PoleSmall i ((fun _ => 128*C) * T.modulus t * (fun x => |x.2.im|⁻¹)) :=
    ((Moving.PoleSmall.const _).mul (.modulus hk)).mul .inverse_height
  refine he.mono ?_
  filter_upwards [hb,ht.margin h hk hi hu,(T.speed_large t 0 _).eventually_ge_atTop 1] with x hb he hv
  have hz : 0 < |x.2.im| := pos_of_mul_pos_left he.pos (zero_le_one.trans hv)
  simp only [Pi.inv_apply,Pi.mul_apply,abs_inv,SmallSlope.slit,abs_of_pos he.positive]
  refine le_trans ?_ (le_abs_self _)
  rw [← div_eq_mul_inv,le_div_iff₀ hz,inv_mul_le_iff₀ he.positive]
  have hg : |x.2.im| ≤ T.breadth t x := le_mul_of_one_le_right (abs_nonneg _) hv
  unfold Grid.width
  linarith only [hg,mul_le_mul_of_nonneg_left hb.1 he.pos.le]

theorem Saturated.scale_small (N : ℕ) : T.PoleSmall i (fun x => P.admits.scale N (P.slit T ord t u x)) := by
  refine ((Moving.PoleSmall.const (P.admits.basePrice N)).mul (ht.slit h hk hi hu)).mono ?_
  filter_upwards [ht.margin h hk hi hu] with x hx
  rw [abs_of_nonneg (zero_le_one.trans P.admits.scale_one)]
  exact (P.admits.scale_bound hx.positive hx.limited).trans (le_abs_self _)

theorem Saturated.factor_small (N : ℕ) : T.PoleSmall i (fun x => P.admits.factor N (P.slit T ord t u x)) :=
  ((ht.scale_small h hk hi hu N).pow (N+2)).mul (.const _)

end SmallSlope
end Hilbert16.Flags.Layout

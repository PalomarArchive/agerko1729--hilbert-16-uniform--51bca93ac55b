module

public import Hilbert16.Transfer.Slopes.Piece

@[expose] public section

/-! A buffered vertical sector on the turning collar.
It leaves room for differentiating the Gevrey estimates. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster.Residue.Grid
open Complex
variable {R : Grid} {u z d c : ℂ} {v : ℝ}

def Contact (c : ℂ) (v : ℝ) := 1/4 ≤ v ∧ (5:ℝ)/8*‖c‖ ≤ |c.im|

lemma Spin.contact (h : Spin u z v) (he : Real.cos z.im ≤ 1/8) (hb : |z.im| ≤ 2*v) :
    Contact (u*exp (-z)) v := by
  have ht : (7:ℝ)/8 ≤ |Real.sin z.im| := by
    nlinarith [h.cosine,Real.sin_sq_add_cos_sq z.im,sq_abs (Real.sin z.im),abs_nonneg (Real.sin z.im)]
  have hh : 5/8*‖u‖ ≤ |(u*exp (-z)).im|/Real.exp (-z.re) := by
    linarith [h.imaginary,h.bound,mul_le_mul h.gain ht (by norm_num) h.right.le]
  refine ⟨by linarith [Real.abs_sin_le_abs (x := z.im)],?_⟩
  simpa [norm_mul,norm_exp,mul_assoc] using (le_div_iff₀ (Real.exp_pos _)).mp hh

lemma Contact.disc (h : Contact c v) (hv : R.Margin c v) (hd : ‖d-c‖ ≤ 2*width v c) :
    vertical d := by
  have hb := (abs_im_le_norm (d-c)).trans hd
  rw [sub_im,abs_sub_comm] at hb
  unfold vertical
  linarith [hv.narrow,hv.ne,h.2,abs_sub_abs_le_abs_sub c.im d.im,norm_sub_norm_le d c]

end Hilbert16.Transfer.Cluster.Residue.Grid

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
include ht h hs

theorem Saturated.contact (hq : q ≤ t) {edge : Filter (β × ℂ)} (he : T.Border t edge) :
    ∀ᶠ x in edge, Grid.Contact (T.eval ord (P.slopeAt t q) x) (T.breadth t x) := by
  have hv := he.annulus
  have hu := ht.unitAt h hs ht.lt hq
  have hh := (he.zone).trans (T.sectors 0 t)
  filter_upwards [(ht.spin h le_rfl ht.lt hu).filter_mono hv,he.narrow (by norm_num : (0:ℝ)<1/8),
    (T.phase_range t 0).filter_mono hh] with x hx hb hz
  rw [slopeAt,P.spinRate_at]
  refine hx.contact ?_ hz.2
  rw [T.radial,mul_comm (1/8:ℝ)] at hb
  exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp hb

end SmallSlope
end Hilbert16.Flags.Layout

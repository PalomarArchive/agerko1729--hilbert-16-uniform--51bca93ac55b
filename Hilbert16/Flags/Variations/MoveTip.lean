module

public import Hilbert16.Flags.ProfileTipChange
public import Hilbert16.Flags.Variations.TipArc

@[expose] public section

/-! A small displacement can be performed on the independent
inputs or after solving for the terminal coordinates. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
attribute [local irreducible] sampleBorder

open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {F : (ι→ℂ) →L[ℂ] ℂ} {x : Point n (ι→ℂ)}
  {D : Tree n (ι→ℂ) (n+1)} {R H : L.Register bg y} {J K : Set (ι→ℂ)}
local notation "𝕖" => (fun k => (Pi.single k (1:ℂ) : Y))

variable {ξ : β → α} {u t : β → ℂ} {a : β → ι→ℂ}
local notation "W" => (P.ordinary L bg)
local notation "z" => (fun x => L.jointPoint bg (ξ x) (u x,W (a x)))

theorem OrdinaryReady.move_tip (hp : P.OrdinaryReady (Complexify.lift y))
    (ha : Tendsto a m (𝓝 (Complexify.lift y))) (ht : Tendsto t m (𝓝 0)) (v : Y) :
    (fun x => P.tipArc L bg v (z x) (t x)) =ᶠ[m]
      (fun x => L.jointPoint bg (ξ x) (u x,W (a x+t x • v))) := by
  have hb := (hp.analytic (L:=L) (bg:=bg)).continuousAt.tendsto.comp ha
  rw [hp.value] at hb
  have hh {b : β → Y} (h : Tendsto b m (𝓝 (Complexify.lift y))) :
      Tendsto (fun x => b x+t x • v) m (𝓝 (Complexify.lift y)) := by
    simpa only [zero_smul,add_zero] using h.add (ht.smul_const v)
  have hs : (fun x => W (a x+t x • v)) =ᶠ[m] fun x => W (W (a x)+t x • v) := by
    refine hp.agree_class (hh ha) (hh hb) ?_
    filter_upwards [ha.eventually (hp.near (L:=L) (bg:=bg))] with x hx
    rw [add_sub_add_right_eq_sub]
    exact hx.1
  filter_upwards [hs] with x hx
  rw [tipArc,point,L.joint_rebuild,hp.restore_eq]
  change L.jointPoint bg (ξ x) (u x,W (W (a x)+t x • v)) = _
  rw [←hx]

end Profile
end Hilbert16.Flags.Layout

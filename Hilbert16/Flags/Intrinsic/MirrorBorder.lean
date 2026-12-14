module

public import Hilbert16.Flags.Intrinsic.MirrorTarget

@[expose] public section

/-! Reflection preserves both the side and collar filters,
including the order of the limits in the collar parameter. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C p : ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d} {y : ι → ℝ}
  (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
namespace TargetFamily
variable (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
include hs h ht

theorem TargetJets.reflect_point : P.reflect.point =ᶠ[m] star ∘ P.point := by
  filter_upwards [h.mirrorMatch ht hs] with x hx
  exact Prod.ext (funext fun i => (congrArg Complex.exp (hx.path i)).trans (exp_conj _)) rfl

theorem TargetJets.reflect_border (i : Fin (n+1)) (side : Bool) :
    P.border p i side ≤ P.reflect.border p i side := by
  have hh := h.mirrorMatch ht hs
  cases side
  · have hk (ε : ℝ) : P.cuff i ε ≤ P.reflect.cuff i ε := by
      apply le_inf inf_le_left
      apply le_principal_iff.mpr
      filter_upwards [hh.filter_mono inf_le_left,le_principal_iff.mp inf_le_right] with x hx he
      exact (hx.collar i).mpr he
    intro S hv
    exact eventually_bind.mpr ((eventually_bind.mp hv).mono fun ε h => hk ε h)
  have hr : P.rim i p ≤ m := P.rim_le ..
  refine le_inf (le_inf hr (le_iInf fun A => le_principal_iff.mpr ?_)) (map_le_iff_le_comap.mp ?_)
  · filter_upwards [P.rim_zone i p A,hh.filter_mono hr] with x he hx
    exact (hx.zone i).mpr he
  refine (P.rim_margin i p).congr' ?_
  filter_upwards [hh.filter_mono hr] with x hx
  exact congrArg₂ (· * ·) (hx.rate i).symm (hx.angle i).symm

end TargetFamily
include hs

theorem sampleBorder_reflect (i : Fin (n+1)) (side : Bool) :
    Tendsto star (L.sampleBorder y bg i side) (L.sampleBorder y bg i side) := by
  intro S hS β m hm d B C p P Q h ht hp
  have hu := hS P.reflect (h.reflect ht hs) ht.reflect hp
  filter_upwards [hu.filter_mono (h.reflect_border hs ht i side),
    (h.reflect_point hs ht).filter_mono (P.border_le p i side)] with x hx he
  rwa [he] at hx

end Hilbert16.Flags.Layout

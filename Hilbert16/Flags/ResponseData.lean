module

public import Hilbert16.Flags.RowPivot

@[expose] public section

/-! The axial derivative and mixed derivative of a
prescribed trial equation on an active region. -/

noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p : ℝ} (P : L.TargetFamily m B (Y := ι → ℂ))
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y w : ι → ℝ) (U : Tree n (ι → ℂ) (n+1)) (Q : β → Gaussian.Request ι d)

def equation (x : β) (p : ℂ × ℂ) :=
  U.root (L.jointPoint bg (P.anchor x) (p.1,(Q x).path y 1 0 p.1+p.2 • lift w))

def lowerPath (x : β) := L.onPath bg U.root (P.anchor x) ((Q x).path y 1 0)

variable {P bg y w U Q} {c : ℂ} {V : Tree n (ι → ℂ) (n+1)}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)

structure SliceControl (P : L.TargetFamily m B (Y := ι → ℂ)) (H : β → ℂ × ℂ → ℂ) (e : Filter β) (c : ℂ) : Prop where
  regular : ∀ᶠ x in e,AnalyticAt ℂ (H x) (↑(P.place x).re,0)
  unit : Tendsto (fun x => slice (H x) (↑(P.place x).re,0)) e (𝓝 c)
  mixed : Tendsto (fun x => deriv (fun u => slice (H x) (u,0)) (↑(P.place x).re:ℂ)) e (𝓝 0)

local notation "H" => P.equation bg y w U Q

include h ht in
theorem TargetJets.slice_control [l.NeBot] (hfar : Tendsto P.anchor m l)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
    (hp : L.RowPivot y bg w U V c A) (h₂ : 2 ≤ p) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),P.SliceControl H (P.part A p i δ) c := by
  let S : L.ArcCenters m B y :=
    ⟨P.anchor,hfar,fun x => (P.place x).re,P.lower,fun x => (Q x).center,ht.value⟩
  let φ := fun x => (Q x).path y 1 0
  have hS : S.Data φ := ArcCenters.requests ht S (h.place.mono fun _ h => ⟨congrArg re h,rfl⟩)
  have ha := hS.slice hg hs hp.outer.profile
  have hb := hS.slice_limit hg hs hp.outer.profile
  have he := hS.mixed hg hs hp.outer.profile hp.axis hp.speed.core.at_base.2.1
  filter_upwards [TestedSpans.derivative hp.slope hp.speed.analytic_center h ht h₂ i] with δ hd
  refine ⟨(ha.mono fun _ h => h.1).filter_mono inf_le_left,hb.mono_left inf_le_left,?_⟩
  exact hd.congr' ((he.mono fun _ h => h.symm).filter_mono inf_le_left)

end Hilbert16.Flags.Layout.TargetFamily

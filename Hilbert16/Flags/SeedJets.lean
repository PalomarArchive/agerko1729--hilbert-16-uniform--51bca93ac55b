module

public import Hilbert16.Flags.VerticalJets

@[expose] public section

/-! Receding derivatives and defect bounds
for the initial real-branch approximation. -/

noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable {P bg w F φ} {v : β → ℝ} {d : ℕ}
  {c : ℝ} [l.NeBot] {W₀ : Filter (Point n (ι → ℂ))}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hv : Tendsto v m (𝓝 0))
local notation "H" => P.equation bg w F φ


include hg hs hp hi ha hv
local notation "z" => P.atHeight v

lemma Data.vertical : Vertical.Recedes (fun x => along (H x)) z m := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp hi
  refine ⟨(Corrects.agrees hg hs hp ha h).mono fun x hx => ?_,fun k => ?_,
    hv.congr' (.of_forall fun x => (point_im _ _).symm)⟩
  · rw [atHeight,point_re];exact hx.regular
  rcases k.eq_zero_or_pos with rfl|hk
  · have h₀ := continuous_ofReal.continuousAt.tendsto.comp (P.real_solve hg hs hp).1
    refine h₀.congr' ?_
    filter_upwards [ha.center] with x hx
    simp only [atHeight,point_re,iteratedDeriv_zero,comp_apply]
    rw [along,move_eq hx]
  let R := Corrects.proxy hg hs hp ha h
  refine ((R.limits hg hs hp k hk).1).congr' ?_
  filter_upwards [Corrects.coefficient hg hs hp ha h k hk] with x hx
  rw [atHeight,point_re,hx]

theorem Data.seed_jets (d k : ℕ) : Tendsto (fun x => ‖iteratedFDeriv ℝ k (seed (H x) d) (z x)‖) m (𝓝 0) := by
  simp only [seed_field]
  exact (ha.vertical hg hs hp hi hv).jets k (d+2)

theorem Data.seed_defects (d k r : ℕ) (hr : k+r ≤ d+2) :
    (fun x => ‖iteratedFDeriv ℝ k (CauchyGreen.dbar (seed (H x) d)) (z x)‖) =o[m] (fun x => |v x|^r) := by
  have ht := (ha.vertical hg hs hp hi hv).defects k (d+2) r hr
  simpa only [seed_field,atHeight,point_im] using ht

end Hilbert16.Flags.Layout.ArcCenters




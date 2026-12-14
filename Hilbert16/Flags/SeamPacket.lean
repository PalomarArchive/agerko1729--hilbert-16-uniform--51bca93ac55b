module

public import Hilbert16.Flags.SeamAdvance
public import Hilbert16.Flags.Intrinsic.RestoredSelection

@[expose] public section

/-! An arbitrary admissible seam input is repiloted by a
Gaussian request. Applying the universal real retraction
preserves every prescribed jet at the selected point. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

variable {H : Point n (ι→ℂ)→ℂ}

variable {d k t : ℕ} {B' : ℝ} {T : L.TargetFamily m B («Y»:=ι→ℂ)}
    (h : P.Origin bg y T φ d)
local notation "ψ" => Profile.interpolant y T φ d
local notation "a₀" => TargetFamily.anchor T
local notation "χ" => state g a₀ ψ
local notation "w₀" => re ∘ TargetFamily.place T

include h

lemma origin_curves : Curves m w₀ φ y (d+2) := ⟨h.seed.regular,h.seed.value,h.seed.jets⟩

lemma Retracts.axis (hg : Retracts L bg P g) :
    ∀ᶠ x in m,∀ᶠ t:ℝ in 𝓝 (w₀ x),g (a₀ x) (t,φ x t)=φ x t := by
  filter_upwards [h.trace,h.seed.regular] with x hx hh
  filter_upwards [hx,hh.2] with t ht he
  rw [←he] at ht ⊢
  exact hg (a₀ x) (t,retract (φ x t)) ht

lemma Section.contact (hg : Section L B y bg P g y) :
    ∀ᶠ x in m,Contact d (χ x) (φ x) (w₀ x) := by
  have he : Tendsto (fun x => (a₀ x,w₀ x)) m (moving l B) :=
    h.far.prodMk (tendsto_principal.mpr T.lower)
  have hs := origin_curves h
  filter_upwards [hs.regular,hg.retracts.axis h,(hs.reaches he).eventually hg.charts,hs.enter (a:=a₀)] with x hx hr hg he
  rw [he] at hg
  have ha := (request_contact (y:=y) (d:=d) (b:=T.ord x) hx.1 hx.2).through hg.analytic
  exact ha.trans (.axis ha.right hx.1 hr)

lemma Section.packet (hg : Section L B' y bg P g y) :
    SolvedTrace P L bg a₀ m B' y χ ψ ∧ ∀ N,∀ᶠ x in m,RayJets y (χ x) N := by
  obtain ⟨C,hC⟩ := h.seed.recedes
  exact ⟨hg.toCarrier.gaussian h.far hC,fun N => hg.toCarrier.gaussian_rays h.far N⟩

theorem Section.repilot (hg : ∀ B,Section L B y bg P g y) (hd : k+2 ≤ d) :
    (∀ᶠ x in m,Contact (k+2) (χ x) (φ x) (w₀ x)) ∧
    (∀ B',SolvedTrace P L bg a₀ m B' y χ ψ) ∧ ∀ N,∀ᶠ x in m,RayJets y (χ x) N := by
  refine ⟨?_,fun B' => ((hg B').packet h).1,((hg B).packet h).2⟩
  filter_upwards [(hg B).contact h] with x hx
  exact ⟨hx.left,hx.right,fun j hj => hx.agrees j (hj.trans hd)⟩

end Hilbert16.Flags.RealProfile


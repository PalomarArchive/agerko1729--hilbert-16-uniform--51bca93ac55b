module

public import Hilbert16.Flags.Variations.VelocityBound

@[expose] public section

/-! Clean numerator and denominator data give uniform speed
bounds on all sufficiently late tests. These bounds are
available before differentiating on the new tests. -/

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

local notation "δs" => (𝓝[>] (0:ℝ))
variable {g : β → L.Register bg y} {a b c : ℝ}

theorem VelocityRecord.uniform (h : P.VelocityRecord R J) (hr : P.Record R J) (ht : Tightens R J m g) :
    ∃ b ≥ (0:ℝ),∀ᶠ x in m,P.BoundsSpeed (g x) b := by
  obtain ⟨-,hr⟩ := hr
  induction P with
  | empty =>
    refine ⟨1,zero_le_one,.of_forall fun _ _ _ _ => .of_forall fun _ => .of_forall fun _ w => ?_⟩
    exact le_of_eq (one_mul ‖w‖).symm
  | step P v D ih =>
    obtain ⟨a,ha,h₁⟩ := ih h.1 hr.1
    obtain ⟨b,hb,h₂⟩ := (show P.Numerators R J D from h.2).bounds_slope ht
    obtain ⟨c,hc,h₃⟩ := hr.2.some.bounds_inverse ht
    refine ⟨a+b*c*a*‖v‖,by positivity,?_⟩
    filter_upwards [h₁,h₂,h₃] with x hx hy hz
    exact hx.step hy hz hb hc

theorem VelocityRecord.limited (h : P.VelocityRecord R J) (hr : P.Record R J) (ht : Tightens R J m g) :
    ∀ᶠ x in m,∀ v,P.Limited (g x) v := by
  obtain ⟨b,hb,hh⟩ := h.uniform hr ht
  exact hh.mono fun _ h => h.limited hb

theorem VelocityRecord.controls (h : P.VelocityRecord R J) (hr : P.Record R J) (ht : Tightens R J m g) :
    ∀ᶠ x in m,P.Safety (g x) ∧ ∀ v,P.Limited (g x) v :=
  (hr.safety ht).and (h.limited hr ht)

end Profile
end Hilbert16.Flags.Layout

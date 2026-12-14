module

public import Hilbert16.Flags.ProfileBounds

@[expose] public section

/-! Save a finite list of clean expressions for the numerator
slopes when a graph is constrained. Global row equalities
persist through transport. -/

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

def Numerators (P : Profile n ι) (R : L.Register bg y) (J : Set Y) (D : Tree n Y (n+1)) :=
  ∀ j,∃ U : Tree n Y (n+1),R.panel.Fits J U ∧ U.Clean ∧
    ∀ i : Fin (n+1),(U.centralBranch (i.val+1)).root = P.slope L bg (𝕖 j) D i

def VelocityRecord (P : Profile n ι) (R : L.Register bg y) (J : Set Y) :=
  P.Each fun Q _ E => Q.Numerators R J E

theorem Numerators.latest (hd : R.panel.Fits J D) (hc : D.Clean)
    (hu : ∀ w,R.panel.Differentiates J ((P.motion L bg w).sense L bg) (P.motion L bg w).atTip (n+1)) :
    P.Numerators R J D := fun j =>
  let A := (GraphTangent.derivative (hu (𝕖 j)) hd hc).some
  ⟨A.tree,A.fits,A.clean,fun i => A.rows _ i.isLt⟩

theorem Numerators.transport (h : P.Numerators R J D) (ht : R.panel.Transports H.panel J K (n+1)) :
    P.Numerators H K D := by
  intro j
  obtain ⟨U,hu,hc,he⟩ := h j
  obtain ⟨E,hE,h₁,_,h₂⟩ := ht _ hu
  obtain ⟨hc,_,h₂⟩ := h₂ hc
  exact ⟨E,hE,hc,fun i => (h₂.branch h₁ i.isLt).trans (he i)⟩

theorem VelocityRecord.transport (h : P.VelocityRecord R J) (ht : R.panel.Transports H.panel J K (n+1)) :
    P.VelocityRecord H K := h.mono fun _ _ _ hu => hu.transport ht

theorem VelocityRecord.extend (h : P.VelocityRecord R J) (ht : R.panel.Transports H.panel J K (n+1))
    (hd : R.panel.Fits J D) (hc : D.Clean)
    (hu : ∀ w,R.panel.Differentiates J ((P.motion L bg w).sense L bg) (P.motion L bg w).atTip (n+1)) :
    (P.step v D).VelocityRecord H K :=
  ⟨h.transport ht,(Numerators.latest hd hc hu).transport ht⟩

end Profile
end Hilbert16.Flags.Layout

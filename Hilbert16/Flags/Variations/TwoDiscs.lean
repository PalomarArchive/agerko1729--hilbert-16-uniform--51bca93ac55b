module

public import Hilbert16.Flags.Variations.Trial
public import Hilbert16.Flags.Variations.Displacement

@[expose] public section

/-! Perturb both inputs of a junction by the same ordinary
displacement on their respective sections. The cost of the upper
derivatives is chosen before choosing the rate of the displacement. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
open Implicit Transfer Spectrum TrialSegment
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y (q+1)} {J : Set Y} {P : Panels n Y}
    {v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ}
    {p : Junction n Y}
local notation "X" => Point n Y
local notation "U" => Complex.re ∘ p.phase

namespace Panels

structure TwoDiscs (P : Panels n Y) (J : Set Y) (q : ℕ)
    (v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ) (p : Junction n Y) (speed : X → ℂ) where
  upper : p.ι → ℂ → X
  lower : p.ι → ℂ → X
  top : Filter (p.ι × ℂ)
  bottom : Filter (p.ι × ℂ)
  c : p.ι → ℂ
  d : p.ι → ℂ
  start : (fun x => upper x (c x)) =ᶠ[p.l] p.before
  start' : (fun x => lower x (d x)) =ᶠ[p.l] p.after
  parent : DiscActions top p.phase upper (v (q+1)) (P.fields (q+1))
  child : P.DiscTrial J q v p bottom lower
  height : X → ℂ
  ok : height ∈ P.fields (q+1)
  original : height ∘ p.before =ᶠ[p.l] p.phase
  slope : v (q+1) height ∘ p.before =ᶠ[p.l] speed ∘ p.before
  slow : Rate p.l (Complex.re ∘ p.phase) 0 (speed ∘ p.before)
  reaches : ∀ᶠ a in atTop, Tendsto (insertChord c (shortStep p.phase a)) (zone p.l) top ∧
    Tendsto (insertChord d (shortStep p.phase a)) (zone p.l) bottom
  crosses : ∀ D : Tree n Y (q+1),P.Fits J D → ∀ᶠ a in atTop,
    let x := fun t => upper t (c t+shortStep p.phase a t)
    let y := fun t => lower t (d t+shortStep p.phase a t)
    Tree.Crossing x y (height ∘ x) p.l D

variable {speed : Point n Y → ℂ}

theorem TwoDiscs.perturbs (h : P.TwoDiscs J q v p speed) (hE : E.root = speed)
    (hD : P.Fits J D) :
    ∃ b,∀ᶠ a in atTop,Nonempty (Perturb p.large p.before p.after D E
      (v (q+1) D.root) (fun t => v q (D.next t).root) b a) := by
  obtain ⟨r,hr,hf⟩ := h.parent.minorant hD.root
  obtain ⟨u,_,hu⟩ := h.parent.minorant h.ok
  let b := min r u
  have hb : b ≤ 0 := (min_le_left ..).trans hr
  refine ⟨b,?_⟩
  filter_upwards [h.reaches,h.crosses D hD] with a ha hd
  let s := shortStep p.phase a
  let x := fun t => h.upper t (h.c t+s t)
  let y := fun t => h.lower t (h.d t+s t)
  have hs := shortStep_rate p.large a
  have hv := h.parent.secant h.ok (hu.weaken (min_le_right r u)) ha.1 p.large hs
  have ht := h.parent.secant hD.root (hf.weaken (min_le_left r u)) ha.1 p.large hs
  have h₁ (F : X → ℂ) : (fun t => F (h.upper t (h.c t))) =ᶠ[p.l] F ∘ p.before :=
    h.start.mono fun _ hx => congrArg F hx
  have h₂ (F : X → ℂ) : (fun t => F (h.lower t (h.d t))) =ᶠ[p.l] F ∘ p.after :=
    h.start'.mono fun _ hx => congrArg F hx
  refine ⟨h.height ∘ x,x,y,s,shortStep p.phase (-a),shortStep_cancel ..,hs,shortStep_rate p.large (-a),hb,?_,?_,?_,hd⟩
  · rw [hE]
    exact secant_pivot (secant_rebase hv ((h₁ _).trans h.original) ((h₁ _).trans h.slope) .rfl) hb h.slow
  · exact secant_rebase ht (h₁ _) (h₁ _) .rfl
  intro t _
  have hk := ring_le_trialRing (hD.next t).mem
  have hc := h.child.1.secant hk (h.child.1.minorant_zero hk h.child.2) ha.2 p.large hs
  exact secant_rebase hc (h₂ _) (h₂ _) .rfl

end Panels
end Hilbert16.Flags

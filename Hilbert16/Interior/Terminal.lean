module

public import Hilbert16.Interior.Library

@[expose] public section

/-! # Finite choices, simultaneous auxiliary coordinates and reversal -/

namespace Hilbert16.Interior

open Dulac Set Function Assembly

noncomputable section

variable (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Closed list of the six real normal forms. A form cannot
supply an unrelated endpoint function or matching relation. -/
inductive Terminal where
  | small (Q : FiniteSpace) (n : ℕ) (L : Box.Label P Q.X n)
  | box (Q : FiniteSpace) (n : ℕ) (B : Box Q.X n) (O : Domain Q.X)
      (K : Set Q.X) (ρ R : ℝ) (A : B.Kit O K ρ R) (D : Frame P) (g : P →L[ℝ] Box.Params Q.X n)
  | root (Q : FiniteSpace) (n : ℕ) (B : Damped Q.X n) (O : Domain Q.X) (K : Set Q.X)
      (ρ R : ℝ) (A : B.Kit O K ρ R) (J : Domain Plane) (D : Frame P) (g : P →L[ℝ] Box.Params Q.X n)
  | large (Q : FiniteSpace) (n : ℕ) (B : Box Q.X n) (O : Domain Q.X) (K : Set Q.X)
      (ρ R : ℝ) (A : Additive.Kit B O K ρ R) (D : Frame P) (up : Bool) (g : P →L[ℝ] Box.Params Q.X n)
  | annulus (Q : FiniteSpace) (m n : ℕ) (L : Additive.Annulus.Label P Q.X m n)
  | two (Q : FiniteSpace) (m n : ℕ) (L : TwoClock.Label P Q.X m n)

variable {P}

def Terminal.entry : Terminal P → Entry P
  | .small _ _ L => Entry.small L
  | .box _ _ _ _ _ _ _ A D g => Entry.box A D g
  | .root _ _ _ _ _ _ _ A J D g => Entry.root A J D g
  | .large _ _ _ _ _ _ _ A D b g => Entry.large A D b g
  | .annulus _ _ _ L => Entry.annulus L
  | .two _ _ _ L => Entry.two L

variable {k : ℕ} (D : Fin k → Terminal P)

abbrev Store := ∀ i : Fin k, (D i).entry.input.X × ℝ

def slots (d : ℕ) (i : Fin k) : Slots (D i).entry.input.X (Aux d (Store D)) where
  put := (ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp
    (ContinuousLinearMap.single ℝ (fun j : Fin k => (D j).entry.input.X × ℝ) i))
  get := (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    (ContinuousLinearMap.snd ℝ _ _))
  undo := by intro v; simp

abbrev Choice (k : ℕ) := Fin k × Bool × Bool

def rules (d : ℕ) (a : Choice k) : Assembly.Rule P (Aux d (Store D)) :=
  let r := (D a.1).entry.rule _ (slots D d a.1) a.2.1
  if a.2.2 then r else flipRule r

def Fits (p : P) (V : Plane → Plane) (U : Set Plane) (x y : Plane) : Prop :=
  ∃ i, (D i).entry.test p V U x y ∨ (D i).entry.test p (-V) U y x

theorem serves (d : ℕ) {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}
    (h : Fits D p V U x y) (hr : Surface.Runs V U x y) :
    ∃ b z, Nonempty (Physical (rules D d b) p V (x,y) z) := by
  obtain ⟨i,h|h⟩ := h
  · obtain ⟨b,z,hz⟩ := (D i).entry.serves _ (slots D d i) p V U x y hr h
    exact ⟨(i,b,true),z,hz⟩
  obtain ⟨b,z,⟨hz⟩⟩ := (D i).entry.serves _ (slots D d i) p (-V) U y x (reverse_run hr) h
  exact ⟨(i,b,false),z,⟨hz.flip⟩⟩

end
end Hilbert16.Interior

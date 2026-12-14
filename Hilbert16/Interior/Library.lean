module

public import Hilbert16.Interior.SmallAction
public import Hilbert16.Interior.AnnulusRule
public import Hilbert16.Interior.TwoRule
public import Hilbert16.Interior.Reverse
public import Hilbert16.Assembly

@[expose] public section

/-!
# A library of explicitly constructed scalar passage rules

An entry carries its own finite-dimensional space of ODE
arguments. Entries can use different coefficient spaces
and numbers of profiles. The tests below concern chart
identities, state bins, profile bounds and scalar margins.
They make no claims about zeros of matching systems.
-/

namespace Hilbert16.Interior

open Dulac Set Function Assembly

noncomputable section

variable (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]

structure FiniteSpace where
  X : Type
  [group : NormedAddCommGroup X]
  [space : NormedSpace ℝ X]
  [dim : FiniteDimensional ℝ X]

attribute [instance] FiniteSpace.group FiniteSpace.space FiniteSpace.dim

def pack [FiniteDimensional ℝ P] : FiniteSpace := {X := P}

structure Entry where
  input : FiniteSpace
  rule : ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z], Slots input.X Z → Bool → Rule P Z
  test : P → (Plane → Plane) → Set Plane → Plane → Plane → Prop
  serves : ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (S : Slots input.X Z)
    (p : P) (V : Plane → Plane) (U : Set Plane) (x y : Plane),
    Surface.Runs V U x y → test p V U x y → ∃ b z, Nonempty (Physical (rule Z S b) p V (x,y) z)

variable {P} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] {m n : ℕ}

namespace Entry

def small (L : Box.Label P Q n) : Entry P where
  input := pack (Args Q n)
  rule _ _ _ S b := ((L.rule b).graph S).anchored.rule
  test p V U x y :=
    L.Relation p V U ∧ (L.g (p,x)).1 ∈ L.O.U ∧
    L.B.Gains (L.D.length (p,x) (x,y)) (L.peakGain p x y) L.A.cap ∧
    ‖L.B.X (L.g (p,x)) (L.D.time (p,x) x)‖ < L.A.cap ∧
    ‖L.B.X (L.g (p,x)) (L.D.time (p,x) y)‖ < L.A.cap ∧ |L.D.state (p,x) x| < L.A.cap
  serves := by
    rintro _ _ _ S p V U x y hr ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact L.serves S hr h₁ h₂ h₃ h₄ h₅ h₆

def box {B : Box Q n} {O : Domain Q} {K : Set Q} {ρ R : ℝ}
    (A : B.Kit O K ρ R) (D : Frame P) (g : P →L[ℝ] Box.Params Q n) : Entry P where
  input := pack (Args Q n)
  rule _ _ _ S b := ((A.rule D g b).graph S).rule
  test p V U x y :=
    D.Regular p V U ∧ B.Relation D g p V U ∧ (∀ q ∈ U, |D.state p q| ≤ R) ∧
    (g p).1 ∈ O.U ∧ 0 ≤ (g p).2.2 ∧ ‖B.X (g p) (D.time p x)‖ < A.cap ∧
    ‖B.X (g p) (D.time p y)‖ < A.cap ∧ |D.state p x| < A.cap ∧
    ∃ m σ, |σ| = 1 ∧ 0 < m ∧ B.Unit D g p U m σ ∧
      |D.state p y-D.state p x| < m*Real.exp (-B.r)*A.cap
  serves := by
    rintro _ _ _ S p V U x y hr ⟨h,hE,hR,hO,hb,hx,hy,h₀,m,σ,hs,hm,hu,hg⟩
    exact A.serves S h hr hE hR hO hb hs hm hu hx hy h₀ hg

def root {B : Damped Q n} {O : Domain Q} {K : Set Q} {ρ R : ℝ}
    (A : B.Kit O K ρ R) (J : Domain Plane) (D : Frame P) (g : P →L[ℝ] Box.Params Q n) : Entry P where
  input := pack (Damped.Independent Q n)
  rule _ _ _ S _ := ((A.rule J D g).graph S).rule
  test p V U x y :=
    D.Regular p V U ∧ B.Relation D g p V U ∧ (∀ q ∈ U, |D.state p q| ≤ R) ∧
    (g p).1 ∈ O.U ∧ 0 < (g p).2.2 ∧ ‖B.toBox.X (g p) (D.time p x)‖ < A.cap ∧
    ‖B.toBox.X (g p) (D.time p y)‖ < A.cap ∧ |D.state p x| < A.cap ∧
    (B.coeff (g p,D.time p x,D.time p y)).2.2 ∈ J.U
  serves := by
    rintro _ _ _ S p V U x y hr ⟨h,hE,hR,hO,hb,hx,hy,h₀,hJ⟩
    exact ⟨true,A.serves J S h hr hE hR hO hb hx hy h₀ hJ⟩

def large {B : Box Q n} {O : Domain Q} {K : Set Q} {ρ R : ℝ}
    (A : Additive.Kit B O K ρ R) (D : Frame P) (up : Bool) (g : P →L[ℝ] Box.Params Q n) : Entry P where
  input := pack (Additive.Input Q n)
  rule _ _ _ S _ := ((A.rule D up g).graph S).rule
  test p V U x y :=
    D.Regular p V U ∧ (∀ u ∈ U, |Additive.detuning D up g (p,u)| < A.width) ∧
    Additive.Relation B D up g p V U ∧ (∀ q ∈ U, |D.state p q| ≤ R) ∧ (g p).1 ∈ O.U ∧
    ‖B.X (g p) (D.time p x)‖ < Additive.cap B.layers A.amplitude ∧
    ‖B.X (g p) (D.time p y)‖ < Additive.cap B.layers A.amplitude ∧
    |D.state p x| < A.G.cap ∧ A.low < Additive.q up (D.time p x,D.time p y)
  serves := by
    rintro _ _ _ S p V U x y hr ⟨h,hs,hE,hR,hO,hx,hy,h₀,hq⟩
    exact ⟨true,A.serves S h hs hr hE hR hO hx hy h₀ hq⟩

def annulus (L : Additive.Annulus.Label P Q m n) : Entry P where
  input := pack (Additive.Annulus.Arg Q m n)
  rule _ _ _ S _ := (L.rule.graph S).anchored.rule
  test p V U x y :=
    L.Relation p V U ∧ (L.g (p,x)).1.1 ∈ L.O.U ∧
    L.A.low < L.D.time (p,x) x ∧ |(L.g (p,x)).2.2 / L.D.time (p,x) x| < L.δ ∧
    L.Small p x x ∧ L.Small p x y ∧ |L.D.state (p,x) x| < L.A.G.cap
  serves := by
    rintro _ _ _ S p V U x y hr ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
    exact ⟨true,L.serves S hr h₁ h₂ h₃ h₄ h₅ h₆ h₇⟩

def two (L : TwoClock.Label P Q m n) : Entry P where
  input := pack (TwoClock.Input Q m n)
  rule _ _ _ S _ := (L.rule.graph S).anchored.rule
  test p V U x y :=
    L.Relation p V U ∧ (L.g (p,x)).1.1 ∈ L.O.U ∧ L.C.slopes (L.g (p,x)).2.2 ∧
    L.Small p x x ∧ L.Small p x y ∧ |L.D.state (p,x) x| < L.G.cap
  serves := by
    rintro _ _ _ S p V U x y hr ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨true,L.serves S hr h₁ h₂ h₃ h₄ h₅ h₆⟩

end Entry
end
end Hilbert16.Interior

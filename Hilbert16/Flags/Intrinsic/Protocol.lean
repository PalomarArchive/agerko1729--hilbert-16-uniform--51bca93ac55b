module

public import Hilbert16.Flags.Intrinsic.Seam
public import Hilbert16.Flags.Freezing.Displacement
public import Hilbert16.Flags.VerticalSigned

@[expose] public section

/-! The analytic realization interface. It acts only on affine states
and successive scalar solves. Enlargements of layouts and ordinary
parameters will be handled by replaying these two operations. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)

def AffineState := ∃ (a : B.Y →L[ℝ] D.box.Y) (c : D.box.Y),
  G.state =ᶠ[B.nearby] fun x => a x.2 + c

inductive InitialValue (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) : (B.X × B.Y → ℂ) → Prop
  | input {F g} (h : D.M.JetDisplaced bg (incline B.Y B.b) F g) :
      InitialValue bg (F ∘ G.pointAt (incline B.Y) Prod.snd)
  | constant (z : ℂ) : InitialValue bg (fun _ => z)
  | ordinary {f : B.Scalar} (h : G.W.Regular f) : InitialValue bg (Complex.ofReal ∘ f)
  | add {f g} (h : InitialValue bg f) (k : InitialValue bg g) : InitialValue bg (f+g)
  | mul {f g} (h : InitialValue bg f) (k : InitialValue bg g) : InitialValue bg (f*g)
  | congr {f g} (h : InitialValue bg f) (he : f =ᶠ[B.nearby] g) : InitialValue bg g

structure RealPivot (P : Parameter) (H : StateGraph D (P.box B)) (F : (P.box B).Scalar) (u : B.Scalar) : Prop where
  free : G.free = H.free
  center : G.c = H.c
  state : G.state =ᶠ[B.nearby] H.state ∘ P.sectionAt u
  limit : Tendsto u B.ranges (𝓝 P.c)
  analytic : ∀ᶠ x in B.ranges, AnalyticAt ℝ u x
  zero : F ∘ P.sectionAt u =ᶠ[B.nearby] 0
  base : Tendsto F (P.box B).ranges (𝓝 0)
  simple : ∃ c : ℝ,c ≠ 0 ∧ Tendsto (Scales.diff F (0,(0,1))) (P.box B).ranges (𝓝 c)

structure Protocol where
  valid : ∀ {α D B}, StateGraph (α:=α) D B → B.GermRing → Prop
  operates : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R → R.Operates
  ordinary : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R →
    ∀ {g : B.Y → ℝ},AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ R.ring
  power : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R → ∀ a,G.W.monomial a ∈ R.ring
  report : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R → G.Reports R
  initial : ∀ {α D B} {G : StateGraph (α:=α) D B},G.AffineState →
    ∃ R bg,valid G R ∧ G.Linked bg ∧ ∀ {f},G.InitialValue bg (Complex.ofReal ∘ f) → f ∈ R.ring
  solve : ∀ {α D B} {G : StateGraph (α:=α) D B} {P H F u R},
    G.RealPivot P H F u → valid H R → F ∈ R.full →
    ∃ S,valid G S ∧ ∀ f ∈ R.full,f ∘ P.sectionAt u ∈ S.ring

end Hilbert16.Insertion.StateGraph

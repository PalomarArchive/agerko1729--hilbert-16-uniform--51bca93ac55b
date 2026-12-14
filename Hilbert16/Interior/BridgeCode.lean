module

public import Hilbert16.Interior.BridgePoly

@[expose] public section

/-!
# Independent arguments for a finite expression

All original coordinates are retained by a linear projection.
The auxiliary coordinates are determined by polynomial jet
equations. Only uniqueness as a germ is required.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

structure Lift (T : Set Atom) (U : Set X) (f : X → Y) where
  a : Atom
  permit : Allowed T a
  V : FiniteSpace
  R : FiniteSpace
  q : V.X →L[ℝ] a.A.X
  back : V.X →L[ℝ] X
  up : X → V.X
  inside : MapsTo (q ∘ up) U a.box
  section' : ∀ x ∈ U, back (up x) = x
  d : V.X → X →L[ℝ] V.X
  poly_d : Poly a q d
  deriv : ∀ x ∈ U, HasFDerivAt up (d (up x)) x
  r : V.X → R.X
  poly_r : Poly a q r
  zero : ∀ x ∈ U, r (up x) = 0
  unique : ∀ x ∈ U, ∀ᶠ v in 𝓝 (up x), r v = 0 → v = up (back v)
  F : V.X → Y
  poly_F : Poly a q F
  output : ∀ x ∈ U, F (up x) = f x

def Code (T : Set Atom) (U : Set X) (f : X → Y) : Prop :=
  ∃ W : Set X, IsOpen W ∧ U ⊆ W ∧ Nonempty (Lift T W f)

variable {T S : Set Atom} {U W : Set X} {f : X → Y}

namespace Lift
variable (L : Lift T U f)

theorem differential (ho : IsOpen U) : DifferentialLift U L.up L.q L.a.f L.a.box := by
  obtain ⟨d,hd,he⟩ := L.poly_d
  exact ⟨ho,fun _ hx => L.inside hx,L.a.analytic,d,hd,fun x hx => (he (L.inside hx)).symm ▸ L.deriv _ hx⟩

theorem derivative (ho : IsOpen U) :
    ∃ g : L.V.X → X →L[ℝ] Y, Poly L.a L.q g ∧ ∀ x ∈ U, HasFDerivAt f (g (L.up x)) x := by
  obtain ⟨d,hd,he⟩ := L.poly_F.derivative
  refine ⟨_,hd.clmComp L.poly_d,fun x hx => ((he _ (L.inside hx)).comp _ (L.deriv x hx)).congr_of_eventuallyEq ?_⟩
  exact (ho.eventually_mem hx).mono fun _ hy => (L.output _ hy).symm

def restrict (h : W ⊆ U) : Lift T W f :=
  {L with
    inside := fun _ hx => L.inside (h hx)
    section' := fun _ hx => L.section' _ (h hx)
    deriv := fun _ hx => L.deriv _ (h hx)
    zero := fun _ hx => L.zero _ (h hx)
    unique := fun _ hx => L.unique _ (h hx)
    output := fun _ hx => L.output _ (h hx) }

end Lift

namespace Code

theorem mono (h : Code T U f) (k : W ⊆ U) : Code T W f := by
  obtain ⟨V,hV,he,L⟩ := h
  exact ⟨V,hV,k.trans he,L⟩

theorem widen (h : Code T U f) (k : T ⊆ S) : Code S U f := by
  obtain ⟨V,hV,he,⟨L⟩⟩ := h
  exact ⟨V,hV,he,⟨{L with permit := L.permit.mono k}⟩⟩

theorem lift (h : Code T U f) : Nonempty (Lift T U f) := by
  obtain ⟨_,_,he,⟨L⟩⟩ := h
  exact ⟨L.restrict he⟩

theorem congr (h : Code T U f) (ho : IsOpen U) {g : X → Y} (he : EqOn f g U) : Code T U g := by
  obtain ⟨L⟩ := h.lift
  exact ⟨U,ho,Subset.rfl,⟨{L with output := fun _ hx => (L.output _ hx).trans (he hx)}⟩⟩

theorem diff (h : Code T U f) : Code T U (fderiv ℝ f) := by
  obtain ⟨V,hV,he,⟨L⟩⟩ := h
  obtain ⟨F,hF,hd⟩ := L.derivative hV
  exact ⟨V,hV,he,⟨{L with F := F,poly_F := hF,output := fun _ hx => (hd _ hx).fderiv.symm}⟩⟩

theorem plain {a : Atom} (ha : Allowed T a) {q : X →L[ℝ] a.A.X}
    (hf : Poly a q f) (hU : MapsTo q U a.box) : Code T U f := by
  refine ⟨_,a.openBox.preimage q.continuous,hU,⟨⟨a,ha,space X,space ℝ,q,ContinuousLinearMap.id ℝ X,id,
    fun _ h => h,fun _ _ => rfl,fun _ => ContinuousLinearMap.id ℝ X,.const _,fun x _ => hasFDerivAt_id x,
    fun _ => 0,.const _,fun _ _ => rfl,fun _ _ => .of_forall fun _ _ => rfl,f,hf,fun _ _ => rfl⟩⟩⟩

theorem atom {a : Atom} (ha : Allowed T a) : Code T a.box a.f :=
  plain ha (q := ContinuousLinearMap.id ℝ a.A.X) .leaf fun _ h => h

theorem polynomial (h : Poly Atom.exponential (0 : X →L[ℝ] ℝ) f) : Code T U f :=
  plain .exp h (fun _ _ => mem_univ _)

theorem var : Code T U id := polynomial .var
theorem const (c : Y) : Code T U (fun _ => c) := polynomial (.const c)
theorem linear (u : X →L[ℝ] Y) : Code T U u := polynomial (.linear u .var)

theorem compact (ho : IsOpen U) (hk : IsCompact (closure U)) (ha : AnalyticOnNhd ℝ f (closure U)) :
    Code T U f := atom (a := ⟨space X,space Y,U,ho,f,ha⟩) (.compact hk)

end Code
end Hilbert16.Interior.Bridge

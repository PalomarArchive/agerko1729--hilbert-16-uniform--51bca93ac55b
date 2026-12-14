module

public import Hilbert16.Interior.BridgeAtom

@[expose] public section

/-! # Polynomial jets on products of independent arguments -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge

variable {X Y Z V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def Poly (a : Atom) (q : X →L[ℝ] a.A.X) (f : X → Y) : Prop :=
  ∃ F, JetPoly a.f q F ∧ EqOn F f (q ⁻¹' a.box)

namespace Poly
variable {a b : Atom} {q : X →L[ℝ] a.A.X} {f : X → Y} {g : X → Z}

theorem of_jet (h : JetPoly a.f q f) : Poly a q f := ⟨f,h,fun _ _ => rfl⟩

theorem const (c : Y) : Poly a q (fun _ => c) := of_jet (.const c)
theorem var : Poly a q id := of_jet .var
theorem leaf : Poly a q (fun x => a.f (q x)) := of_jet (.leaf .base)

theorem derivative (hf : Poly a q f) :
    ∃ d : X → X →L[ℝ] Y, Poly a q d ∧ ∀ x, q x ∈ a.box → HasFDerivAt f (d x) x := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨d,hd,hv⟩ := hF.derivative a.analytic
  refine ⟨d,of_jet hd,fun x hx => (hv _ hx).congr_of_eventuallyEq ?_⟩
  exact ((a.openBox.preimage q.continuous).eventually_mem hx).mono fun _ h' => (h h').symm

theorem pull (hf : Poly a q f) (p : V →L[ℝ] X) : Poly a (q.comp p) (fun x => f (p x)) := by
  obtain ⟨F,hF,h⟩ := hf
  exact ⟨_,hF.pull p,fun _ hx => h hx⟩

theorem linear (u : Y →L[ℝ] V) (hf : Poly a q f) : Poly a q (fun x => u (f x)) := by
  obtain ⟨F,hF,h⟩ := hf
  exact ⟨_,hF.linear u,fun _ hx => congrArg u (h hx)⟩

theorem pair (hf : Poly a q f) (hg : Poly a q g) : Poly a q (fun x => (f x,g x)) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.pair hG,fun _ hx => Prod.ext (h hx) (k hx)⟩

theorem add {g : X → Y} (hf : Poly a q f) (hg : Poly a q g) : Poly a q (fun x => f x+g x) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.add hG,fun _ hx => congrArg₂ (·+·) (h hx) (k hx)⟩

theorem sub {g : X → Y} (hf : Poly a q f) (hg : Poly a q g) : Poly a q (fun x => f x-g x) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.sub hG,fun _ hx => congrArg₂ (·-·) (h hx) (k hx)⟩

theorem bilin (u : Y →L[ℝ] Z →L[ℝ] V) (hf : Poly a q f) (hg : Poly a q g) :
    Poly a q (fun x => u (f x) (g x)) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.bilin u hG,fun _ hx => congrArg₂ (fun x y => u x y) (h hx) (k hx)⟩

theorem clmComp {f : X → Y →L[ℝ] Z} {g : X → V →L[ℝ] Y} (hf : Poly a q f) (hg : Poly a q g) :
    Poly a q (fun x => (f x).comp (g x)) := hf.bilin (ContinuousLinearMap.compL ℝ V Y Z) hg

theorem clmProd {f : X → V →L[ℝ] Y} {g : X → V →L[ℝ] Z} (hf : Poly a q f) (hg : Poly a q g) :
    Poly a q (fun x => (f x).prod (g x)) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.clmProd hG,fun _ hx => congrArg₂ (fun u v => u.prod v) (h hx) (k hx)⟩

theorem left (hf : Poly a q f) (r : X →L[ℝ] b.A.X) : Poly (a.prod b) (q.prod r) f := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := project_poly (a := a) (b := a.prod b) (ContinuousLinearMap.fst ℝ _ _)
    (ContinuousLinearMap.inl ℝ _ _) (ContinuousLinearMap.fst ℝ _ _) (fun _ => rfl)
    (fun _ hx => hx.1) (fun _ _ => rfl) (q := q.prod r) hF
  exact ⟨G,hG,fun _ hx => (k hx).trans (h hx.1)⟩

theorem right (hf : Poly a q f) (r : X →L[ℝ] b.A.X) : Poly (b.prod a) (r.prod q) f := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := project_poly (a := a) (b := b.prod a) (ContinuousLinearMap.snd ℝ _ _)
    (ContinuousLinearMap.inr ℝ _ _) (ContinuousLinearMap.snd ℝ _ _) (fun _ => rfl)
    (fun _ hx => hx.2) (fun _ _ => rfl) (q := r.prod q) hF
  exact ⟨G,hG,fun _ hx => (k hx).trans (h hx.2)⟩

end Poly
end Hilbert16.Interior.Bridge

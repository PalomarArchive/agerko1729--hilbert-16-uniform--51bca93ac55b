module

public import Hilbert16.Insertion.First.Contacts
public import Hilbert16.Insertion.First.Solve

@[expose] public section

/-! Read all independent inputs of the activated outer solve
in the physical workspace and recover the absolute time coordinate. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)

namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)

abbrev Return := OuterSolve P.top P.contacts

theorem state_core (h : Core X.box.ranges X.graph.state) : Core P.box.ranges P.G.state := by
  have he : P.G.state = (C.upper W).state ∘ P.read := funext fun z => congrArg Prod.snd (P.physical z).symm
  rw [he]
  exact ((C.upper W).state_core h c).pre P.read.toContinuousLinearMap P.goes

theorem monomial (e : Exponent (D.n+1)) :
    P.top.chart.W.monomial e = (D.W.monomial e ∘ (C.upper W).physical) ∘ P.read := by
  rw [P.G.mono,P.I.mono]
  exact funext fun z => congrArg _ (P.physical z).symm

namespace Return
variable {P} (S : P.Return)

abbrev free : S.Y.box.X →L[ℝ] Insertion.X D.f := P.free.toContinuousLinearMap.comp S.first
theorem onto : Surjective S.free := P.free.surjective.comp S.surj

abbrev p : S.Y.points → (C.upper W).Inputs := P.read ∘ S.project
abbrev rest : S.Y.points →L[ℝ] W.Inputs := P.lower.toContinuousLinearMap.comp S.lift
abbrev height := P.residual ∘ S.project
def input (z : S.Y.points) := (S.rest z,S.height z)

theorem rest_eq (z) : S.rest z = (S.free z.1,(S.ordinary z.2).1) := rfl

theorem factor (z) : S.p z = C.raise W (S.rest z,(P.axis.unpack (S.project z)).2) := by
  have ht := P.put (P.axis.unpack (S.project z))
  rw [P.axis.put_unpack,S.unpack] at ht
  exact ht

theorem split {q : ℕ → W.Inputs} (h : Tendsto q atTop (W.ranges c)) (z) :
    ((C.raisedAxis h).unpack (S.p z)).1 = S.rest z := by
  rw [S.factor,← C.raised_put h]
  exact congrArg Prod.fst ((C.raisedAxis h).injective ((C.raisedAxis h).put_unpack _))

theorem equation : S.height =ᶠ[S.Y.box.nearby] fun z => S.width z * S.ratio z := by
  change (P.residual ∘ S.project) =ᶠ[_] _
  rw [← P.pivot_eq]
  exact S.value

theorem arrives : Tendsto S.p S.Y.box.ranges ((C.upper W).ranges c) := P.goes.comp S.goes

theorem presence : AffineCore S.Y.box.ranges S.p := S.affine.post P.read.toContinuousLinearMap

theorem anchor : ∀ᶠ i in atTop, S.p (S.Y.box.atHit i) = x (P.τ (S.τ i)) :=
  S.hit.mono fun _ h => (congrArg P.read h).trans (P.hit _)

theorem forward_eq : S.input = (P.lower.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) ∘
    changePivot P.contacts ∘ S.project := by
  funext z
  change _ = (P.lower (P.axis.unpack (S.project z)).1,pivot P.contacts (S.project z))
  rw [S.unpack,P.pivot_eq]
  rfl

theorem forward_goes : Tendsto S.input S.Y.box.ranges (W.ranges c ×ˢ 𝓝 0) := by
  rw [S.forward_eq]
  have ht := (change_goes P.contacts).comp S.goes
  exact ((P.inner.comp tendsto_fst).prodMk tendsto_snd).comp ht

theorem program {J : HitFloor} {T : P.top.fields}
    (hf : Calculated P.top.chart J T P.residual)
    (hv : (J.pull S.inc.tendsto_atTop).Visible (S.width ∘ S.Y.box.atHit)) :
    Program K P.top J T S.Y (insert S.width (pulled T S.project)) S.τ S.project := by
  rw [← P.pivot_eq] at hf
  exact S.record hf hv
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre

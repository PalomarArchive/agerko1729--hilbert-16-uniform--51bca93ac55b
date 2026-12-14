module

public import Hilbert16.Insertion.SquareImage

@[expose] public section

/-! Restore the unsolved ordinary variable above a workspace,
without moving any of its independent width inputs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}

theorem same_free : C.H.free = X.graph.free := by
  let p := ContinuousLinearMap.fst ℝ X.box.X A.E
  let a := C.H.free.toContinuousLinearMap.comp p
  let b := X.graph.free.toContinuousLinearMap.comp p
  have h : a =ᶠ[A.rest.nearby] b := C.agree.fun_comp Prod.fst
  obtain ⟨_,hu⟩ := (A.rest.hits.eventually (eventually_bind.mp h)).exists
  have he := EventuallyEq.fderiv_eq (𝕜 := ℝ) hu
  rw [a.fderiv,b.fderiv] at he
  exact ContinuousLinearEquiv.ext <| funext fun v => DFunLike.congr_fun he (v,0)

variable (W : Workspace C.lower D)
abbrev upper : Workspace X D := ⟨W.slots,W.widths,W.tower,W.P⟩

theorem same_project : (C.upper W).project = W.project := by
  change X.graph.free.symm.toContinuousLinearMap.comp W.slots.first = C.H.free.symm.toContinuousLinearMap.comp W.slots.first
  rw [C.same_free]

theorem upper_free : (C.upper W).free = W.free := by
  unfold Workspace.free
  rw [C.same_project W]

def raise (q : W.Inputs × ℝ) : (C.upper W).Inputs := (q.1.1,A.read (q.1.2.1,q.2),q.1.2.2)

theorem raise_original (q : W.Inputs × ℝ) : (C.upper W).original (C.raise W q) = A.put (W.original q.1,q.2) :=
  Prod.ext (DFunLike.congr_fun (C.same_project W) q.1.1) rfl

def axisEquiv : (W.Ord × ℝ) ≃ₗ[ℝ] (C.upper W).Ord where
  toFun q := (A.e (q.1.1,q.2),q.1.2)
  invFun q := (((A.e.symm q.1).1,q.2),(A.e.symm q.1).2)
  left_inv q := by simp
  right_inv q := by simp
  map_add' u v := Prod.ext (A.e.map_add (u.1.1,u.2) (v.1.1,v.2)) rfl
  map_smul' r v := Prod.ext (A.e.map_smul r (v.1.1,v.2)) rfl

variable {W} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))

abbrev raisedBox : Box where
  X := D.box.X
  freeX := D.box.freeX
  Y := (C.upper W).Ord
  free := W.free
  x := Prod.fst ∘ p
  hx := tendsto_fst.comp h
  b := (X.box.b,c)
  y := fun _ => (X.box.b,c)
  hy := tendsto_const_nhds

abbrev raisedAxis : (C.raisedBox h).Axis := ⟨W.Ord,(C.axisEquiv W).toContinuousLinearEquiv,(A.origin,0)⟩

theorem raised_time : (C.raisedAxis h).t = A.t := rfl
theorem raised_base : (C.raisedAxis h).b = (A.b,c) := Prod.ext rfl (sub_zero _)
theorem raised_put (q : W.Inputs × ℝ) : (C.raisedAxis h).put q = C.raise W q :=
  Prod.ext rfl (Prod.ext rfl (zero_add _))
theorem raised_ranges : (C.raisedBox h).ranges = (C.upper W).ranges c :=
  congrArg (fun l => l ×ˢ 𝓝 (X.box.b,c)) (C.upper_free W).symm
theorem rest_ranges : (C.raisedAxis h).rest.ranges = W.ranges c :=
  congrArg (fun b => W.free ×ˢ 𝓝 b) (C.raised_base h)

end Hilbert16.Insertion.Vertex.Centre

module

public import Hilbert16.Insertion.StateGraph

@[expose] public section

/-! A convergent extra ordinary input without changing the scale layout. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {α : Type} {D : System α} {B : Box}

structure Parameter where
  σ : ℕ → ℕ
  inc : StrictMono σ
  u : ℕ → ℝ
  c : ℝ
  lim : Tendsto u atTop (𝓝 c)

namespace Parameter
variable (P : Parameter) (B : Box)

abbrev box : Box where
  X := B.X
  Y := B.Y × ℝ
  free := B.free
  x := B.x ∘ P.σ
  y := fun i => (B.y (P.σ i),P.u i)
  b := (B.b,P.c)
  hx := B.hx.comp P.inc.tendsto_atTop
  hy := (B.hy.comp P.inc.tendsto_atTop).prodMk_nhds P.lim

def old : (P.box B).X × (P.box B).Y →L[ℝ] B.X × B.Y :=
  (ContinuousLinearMap.fst _ _ _).prod
    ((ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _))

def value : (P.box B).X × (P.box B).Y →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)

theorem values : Tendsto (P.value B) (P.box B).ranges (𝓝 P.c) :=
  (continuous_snd.tendsto _).comp tendsto_snd

theorem goes : Tendsto (P.old B) (P.box B).ranges B.ranges :=
  tendsto_fst.prodMk ((continuous_fst.tendsto _).comp tendsto_snd)

variable {B}

def graph (G : StateGraph D B) : StateGraph D (P.box B) where
  seeds := (fun f => f ∘ P.old B) '' G.seeds
  free := G.free
  state := G.state ∘ P.old B
  c := G.c
  total := G.total
  inputs := G.inputs
  target := G.target.comp (P.goes B)
  analytic := ((P.goes B).eventually G.analytic).mono fun z h => h.comp ((P.old B).analyticAt z)
  bounded y := by
    obtain ⟨K,hK,h⟩ := G.bounded y.1
    exact ⟨K,hK,(tendsto_fst.prodMk ((continuous_fst.tendsto y).comp tendsto_snd)).eventually h⟩

variable (A : B.Axis)

def extend (_P : Parameter) (A : B.Axis) : ((A.E × ℝ) × ℝ) ≃ₗ[ℝ] (B.Y × ℝ) where
  toFun q := (A.e (q.1.1,q.2),q.1.2)
  invFun q := (((A.e.symm q.1).1,q.2),(A.e.symm q.1).2)
  left_inv q := by simp
  right_inv q := by simp
  map_add' u v := Prod.ext (A.e.map_add (u.1.1,u.2) (v.1.1,v.2)) rfl
  map_smul' r v := Prod.ext (A.e.map_smul r (v.1.1,v.2)) rfl

abbrev axis : (P.box B).Axis :=
  ⟨A.E × ℝ,(P.extend A).toContinuousLinearEquiv,(A.origin,0)⟩

def lower : (P.axis A).rest.X × (P.axis A).rest.Y →L[ℝ] A.rest.X × A.rest.Y :=
  (ContinuousLinearMap.fst _ _ _).prod
    ((ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _))

theorem square_axis (u : (P.axis A).rest.X × (P.axis A).rest.Y) (v : ℝ) :
    P.old B ((P.axis A).put (u,v)) = A.put (P.lower A u,v) := rfl

theorem time : (P.axis A).t = A.t := rfl

theorem lower_goes : Tendsto (P.lower A) (P.axis A).rest.ranges A.rest.ranges :=
  tendsto_fst.prodMk ((continuous_fst.tendsto (P.axis A).rest.b).comp tendsto_snd)

theorem base : (P.axis A).rest.b = (A.b,P.c) := Prod.ext rfl (sub_zero _)

theorem anchor (i) : (P.axis A).rest.y i = (A.y (P.σ i),P.u i) := Prod.ext rfl (sub_zero _)

theorem dim : (P.axis A).rest.dim = B.dim := by
  rw [← A.dim]
  simp only [Box.dim,Axis.rest,axis,Module.finrank_prod,Module.finrank_self]

abbrev trial : (P.axis A).rest.Axis :=
  ⟨A.E, ContinuousLinearEquiv.refl ℝ _,0⟩

@[simp] theorem coords (z) : (P.trial A).coords z = z := sub_zero _
@[simp] theorem read (z) : (P.trial A).read z = z := zero_add _

end Parameter
end Hilbert16.Insertion

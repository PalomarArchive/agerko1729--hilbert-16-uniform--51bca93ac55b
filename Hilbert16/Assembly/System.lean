module

public import Hilbert16.Assembly.Link
public import Hilbert16.Assembly.Intersection
public import Hilbert16.Targets

@[expose] public section

/-!
# Assembling the graph and transfer equations (§13)

A rule uses a common parameter space and a common auxiliary
space. Unused auxiliary slots can be set to zero by identity
equations. All auxiliaries remain independent unknowns in
the word datum. Adjacent rules share their endpoint variables.
-/

namespace Hilbert16.Assembly

open Set Filter Function Dulac
open scoped Topology

noncomputable section

abbrev Ends := Plane × Plane
abbrev I (k : ℕ) := Fin (k+1)
abbrev Vars (k : ℕ) (Z : Type) := (I k → Plane) × (I k → Z)
abbrev Eqs (k : ℕ) (Z : Type) := (I k → Z) × Cyclic.Rows k

variable (P Z : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev Rule := Datum P (Ends × Z) (Z × ℝ)

variable {P Z} {k : ℕ}

/-- The top component of a rule is its auxiliary graph block.
The bottom component is its scalar transfer residual. -/
structure Physical (R : Rule P Z) (p : P) (V : Plane → Plane) (e : Ends) (z : Z) where
  inside : (p,e,z) ∈ R.dom.U
  graph : (R.eqn p (e,z)).1 = 0
  regular : Surjective (fderiv ℝ (fun a => (R.eqn p (e,a)).1) z)
  U : Set Plane
  open_U : IsOpen U
  passage : Surface.Runs V U e.1 e.2
  residual : Ends → ℝ
  analytic : AnalyticAt ℝ residual e
  nonzero : fderiv ℝ residual e ≠ 0
  reduced : ∀ᶠ u in 𝓝 (e,z), (R.eqn p u).1 = 0 → (R.eqn p u).2 = residual u.1
  vanishes : ∀ᶠ b in 𝓝 e, Surface.Runs V U b.1 b.2 → residual b = 0

variable {R : Rule P Z} {p : P} {V : Plane → Plane} {e : Ends} {z : Z}

theorem Physical.solves (h : Physical R p V e z) : R.eqn p (e,z) = 0 :=
  Prod.ext h.graph ((h.reduced.self_of_nhds h.graph).trans (h.vanishes.self_of_nhds h.passage))

def port (i : I k) : Vars k Z →L[ℝ] Ends × Z :=
  (((ContinuousLinearMap.proj i).prod (ContinuousLinearMap.proj (finRotate (k+1) i))).comp
    (ContinuousLinearMap.fst ℝ _ _)).prod ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

theorem port_apply (i : I k) (x : Vars k Z) :
    port i x = ((x.1 i,x.1 (finRotate (k+1) i)),x.2 i) := rfl

def input (i : I k) : P × Vars k Z →L[ℝ] P × Ends × Z :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((port i).comp (ContinuousLinearMap.snd ℝ _ _))

variable (L : I k → Rule P Z)

def system : Datum P (Vars k Z) (Eqs k Z) where
  dom := Domain.all fun i => (L i).dom.pull (input i) (input (P := P) (Z := Z) i).analyticAt
  f q := (fun i => ((L i).f (input i q)).1,fun i => ((L i).f (input i q)).2)
  analytic q h := by
    have ha (i) := ((L i).analytic _ ((Domain.mem_all _ _).mp h i)).comp ((input i).analyticAt q)
    exact (analyticAt_pi_iff.mpr fun i => analyticAt_fst.comp (ha i)).prod
      (analyticAt_pi_iff.mpr fun i => analyticAt_snd.comp (ha i))

def target (p : P) (V : Plane → Plane) (C : Set Plane) (x : Vars k Z) : Prop :=
  (∀ i, x.1 i ∈ C) ∧ ∀ i, Nonempty (Physical (L i) p V (port i x).1 (x.2 i))

theorem target_mem {C : Set Plane} {x : Vars k Z} (h : target L p V C x) : x ∈ (system L).fibre p := by
  let h' := fun i => Classical.choice (h.2 i)
  refine ⟨(Domain.mem_all _ _).mpr (fun i => (h' i).inside),Prod.ext ?_ ?_⟩
  · exact funext fun i => congrArg Prod.fst (h' i).solves
  exact funext fun i => congrArg Prod.snd (h' i).solves

def word [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] (param : Poly → Poly → P) : Word where
  P := P
  X := Vars k Z
  Y := Eqs k Z
  system := system L
  param := param
  target A B := target L (param A B) (field A B)

end
end Hilbert16.Assembly

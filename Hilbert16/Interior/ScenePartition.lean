module

public import Hilbert16.Interior.SceneClassification
public import Hilbert16.Interior.BridgeTransfers

@[expose] public section

/-! # A uniform passage library from local tested normal forms -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Projection Dulac

variable {d : ℕ} {t : Test (RegularField d)}

/-- A family of transfer rules on a tested locus, allowed to
read finitely many ordinary parameters through a projection.
The locus may later be cut by competing tests. -/
structure Family (M : Set Bridge.Atom) (t : Test (RegularField d)) where
  param : FiniteSpace
  value : RegularField d → param.X
  vertical : ∀ a x, x ∈ interior (region t a) → (a.V x).1 ≠ 0
  lifts : ∀ (P : FiniteSpace) (g : P.X →L[ℝ] param.X),
    ∃ n, ∃ T : Fin n → Terminal P.X, (∀ i, Bridge.WrittenEntry M (T i).entry) ∧ ∀ a p, g p = value a →
      ∀ x y, Surface.Runs a.V (interior (region t a)) x y →
        ∃ U, interior (region t a) ⊆ U ∧ Fits T p a.V U x y

def coveredOn (M : Set Bridge.Atom) (U : Generic (RegularField d)) :=
  ∃ t, Decision square t ∧ Supports U t ∧ Nonempty (Family M t)

def covered (U : Generic (RegularField d)) := ∀ M, Bridge.Supply M → coveredOn M U

theorem thin.family {M : Set Bridge.Atom} (h : thin t) : Nonempty (Family M t) := by
  refine ⟨⟨pack ℝ,fun _ => 0,fun a x hx => ?_,fun P _ => ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun a _ _ x y hr => ?_⟩⟩⟩
  · simp [h a] at hx
  have hx := hr.start
  simp [h a] at hx

theorem written_partition {M : Set Bridge.Atom} (h : ∀ U : Generic (RegularField d), coveredOn M U) :
    ∃ P : FiniteSpace, ∃ A : Partition d P.X, ∀ i, Bridge.WrittenEntry M (A.chart i).entry := by
  classical
  obtain ⟨n,t,ht,hc⟩ := finite h
  let A (i : Fin n) : Family M (t i) := Classical.choice ((ht i).2.elim thin.family id)
  let P := pack (∀ i : Fin n, (A i).param.X)
  let g (i) : Ambient d P.X →L[ℝ] (A i).param.X :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let f (p q : Poly) : P.X := if h : p.totalDegree ≤ d ∧ q.totalDegree ≤ d ∧ p ≠ 0 then
    fun i => (A i).value ⟨(p,q),h⟩ else 0
  have hf (i) (a : RegularField d) : g i (param d P.X f a.val.1 a.val.2) = (A i).value a := by
    change f a.val.1 a.val.2 i = _
    rcases a with ⟨⟨p,q⟩,ha⟩
    change f p q i = _
    change p.totalDegree ≤ d ∧ q.totalDegree ≤ d ∧ p ≠ 0 at ha
    have he : f p q = fun i => (A i).value ⟨(p,q),ha⟩ := dite_eq_left ha
    exact congrFun he i
  choose m T hW hT using fun i => (A i).lifts (pack (Ambient d P.X)) (g i)
  let e := Fintype.equivFin (Σ i, Fin (m i))
  let C := fun j => T (e.symm j).1 (e.symm j).2
  let S := fun z : Fin n × RegularField d => region (Selection.first t (some z.1)) z.2
  have hs (i a) : interior (S (i,a)) ⊆ interior (region (t i) a) :=
    interior_mono fun _ h => ⟨h.1,h.2.1⟩
  have hp := Selection.presented t encoded (fun i => (ht i).1) (isCompact_closedBall (0 : Plane) 1)
    (fun _ => Metric.ball_subset_closedBall)
  refine ⟨P,⟨n,S,hp.reparam (fun z : Fin n × RegularField d => (some z.1,z.2)),?_,?_,?_,_,f,C,?_⟩,fun j => hW (e.symm j).1 (e.symm j).2⟩
  · intro a i j hij
    refine disjoint_left.mpr fun z hi hj => ?_
    have he := (Selection.unique t a z).unique (interior_subset hi).2 (interior_subset hj).2
    exact hij (Option.some.inj he)
  · intro a x _ ht hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (A i).vertical _ _ (hs i a hi) ht
  · intro a x hx
    obtain ⟨i,hi,_⟩ := Selection.unique t a x
    cases i with
    | none => obtain ⟨j,hj⟩ := hc a x hx; exact (hi j hj).elim
    | some i => exact .inr ⟨i,hx,hi⟩
  intro a i x y hr
  have hr' : Surface.Runs a.V (interior (region (t i) a)) x y := by
    obtain ⟨L,γ,hL,hx,hy,h⟩ := hr
    exact ⟨L,γ,hL,hx,hy,fun t ht => ⟨(h t ht).1,hs i a (h t ht).2⟩⟩
  obtain ⟨U,hU,j,hj⟩ := hT i a _ (hf i a) x y hr'
  refine ⟨U,(hs i a).trans hU,e ⟨i,j⟩,?_⟩
  have he : C (e ⟨i,j⟩) = T i j := by unfold C; rw [e.symm_apply_apply]
  rw [he]
  exact hj

theorem partition_of_local (h : ∀ U : Generic (RegularField d), covered U) :
    ∃ P : FiniteSpace, Nonempty (Partition d P.X) := by
  obtain ⟨P,A,_⟩ := written_partition (fun U => h U _ Bridge.supply_transfers)
  exact ⟨P,⟨A⟩⟩

end Hilbert16.Interior.Scene

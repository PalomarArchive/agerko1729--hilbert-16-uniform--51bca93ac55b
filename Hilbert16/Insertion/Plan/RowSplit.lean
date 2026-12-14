module

public import Hilbert16.Insertion.Plan.Lift

@[expose] public section

/-! # Separating equations imposed exactly from coarse and simple centre equations -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

structure RowSplit (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Exact : Type
  Extra : Type
  [exGroup : NormedAddCommGroup Exact]
  [exSpace : NormedSpace ℝ Exact]
  [exFin : FiniteDimensional ℝ Exact]
  [extraGroup : NormedAddCommGroup Extra]
  [extraSpace : NormedSpace ℝ Extra]
  [extraFin : FiniteDimensional ℝ Extra]
  eqv : E ≃L[ℝ] Exact × Extra

attribute [instance] RowSplit.exGroup RowSplit.exSpace RowSplit.exFin RowSplit.extraGroup RowSplit.extraSpace RowSplit.extraFin

namespace RowSplit
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : RowSplit E)

def keep : E →L[ℝ] r.Exact := (ContinuousLinearMap.fst ℝ _ _).comp r.eqv.toContinuousLinearMap
def omitRow : E →L[ℝ] r.Extra := (ContinuousLinearMap.snd ℝ _ _).comp r.eqv.toContinuousLinearMap

def all (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : RowSplit E where
  Exact := E
  Extra := Fin 0 → ℝ
  eqv := (ContinuousLinearEquiv.prodUnique ℝ E _).symm

def omitLast : RowSplit (E × ℝ) where
  Exact := r.Exact
  Extra := r.Extra × ℝ
  eqv := (r.eqv.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)

variable {H V : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def extend (a : V ≃L[ℝ] E × H) : RowSplit V where
  Exact := r.Exact × H
  Extra := r.Extra
  eqv := (((a.trans (r.eqv.prodCongr (ContinuousLinearEquiv.refl ℝ H))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)).trans
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr (ContinuousLinearEquiv.prodComm ℝ _ _))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm

end RowSplit

variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}

namespace Surface
variable {s : u.Surface} {t : v.Surface} {r : w.Surface}

variable (s) (a : RowSplit s.E)
def exactMatrix (p : u.W.Inputs) := u.W.original.prod (a.keep.comp (fderiv ℝ s.F p))

def Regular := ∃ j : ℕ → (B.points × a.Exact) →L[ℝ] u.W.Inputs,
  L.Moderate j ∧ ∀ᶠ i in atTop,LeftInverse (j i) (s.exactMatrix a (u.p (X.box.atHit i))) ∧
    RightInverse (j i) (s.exactMatrix a (u.p (X.box.atHit i)))

theorem Regular.all (h : s.Square (D:=B.box) u.W.original) : s.Regular (.all s.E) := h

theorem Regular.rank (h : s.Regular a) :
    Module.finrank ℝ u.W.Inputs = Module.finrank ℝ (B.points × a.Exact) := by
  obtain ⟨i,hi,hj⟩ := h.choose_spec.2.exists
  exact (LinearEquiv.ofBijective (s.exactMatrix a (u.p (X.box.atHit i))).toLinearMap ⟨hi.injective,hj.surjective⟩).finrank_eq

end Surface
end View
end Hilbert16.Insertion


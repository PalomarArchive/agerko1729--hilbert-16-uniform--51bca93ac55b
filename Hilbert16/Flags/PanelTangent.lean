module

public import Hilbert16.Flags.PhaseSlope

@[expose] public section

/-! If the velocity has no negative charge at this level,
the mixed sum contributes nothing to the central coefficient
of a clean row. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
local notation "U" => Complex.re ∘ W

local notation "Ω" => Point n Y → ℂ
variable (D E : Tree n Y (q+1)) (H : ℝ → Point n Y → ℂ)
def tangentSupport := Support.origin.union (D.support.union (D.support.plus E.support))
def tangentCoeff (t : ℝ) := H t + D.eulerCoeff E t
def tangentAt (x y : X → Point n Y) (W : X → ℂ) (t : ℝ) :=
  incomingTerm y W H t + incomingTerm y W D.eulerTerm t * (E.root ∘ x)

theorem tangentSupport_nonneg (hd : 0 ∈ lowerBounds D.support.set) (he : 0 ∈ lowerBounds E.support.set) :
    0 ∈ lowerBounds (D.tangentSupport E).set := by
  rintro t (rfl|h|⟨u,hu,v,hv,rfl⟩)
  · exact le_rfl
  · exact hd h
  exact add_nonneg (hd hu) (he hv)

theorem euler_off (t : ℝ) (ht : t ∉ (D.support.plus E.support).set) : D.eulerCoeff E t = 0 := by
  rw [eulerCoeff,Support.pairs_empty _ _ ht,Finset.sum_empty]

theorem sum_incoming {S T : Support} (hs : S.set ⊆ T.set) (ho : ∀ t ∉ S.set,H t = 0) (d : ℝ) :
    (∑ t ∈ T.cut d,incomingTerm y W H t) = ∑ t ∈ S.cut d,incomingTerm y W H t := by
  symm
  refine Finset.sum_subset (fun _ h => Support.mem_cut.mpr ⟨hs (Support.mem_cut.mp h).1,(Support.mem_cut.mp h).2⟩)
    fun t ht hu => ?_
  rw [incomingTerm,ho _ (fun h => hu (Support.mem_cut.mpr ⟨h,(Support.mem_cut.mp ht).2⟩))]
  ext; simp

theorem incoming_tangent (ho : ∀ t ∉ D.support.set,H t = 0) (d : ℝ) :
    (∑ t ∈ (D.tangentSupport E).cut d,incomingTerm y W (D.tangentCoeff E H) t) =
      (∑ t ∈ D.support.cut d,incomingTerm y W H t) +
      (∑ t ∈ (D.support.plus E.support).cut d,incomingTerm y W (D.eulerCoeff E) t) := by
  have hh (t : ℝ) : incomingTerm y W (D.tangentCoeff E H) t =
      incomingTerm y W H t + incomingTerm y W (D.eulerCoeff E) t := by
    ext; simp only [incomingTerm,tangentCoeff,Pi.mul_apply,Pi.add_apply,comp_apply,mul_add]
  simp_rw [hh]
  rw [Finset.sum_add_distrib]
  exact congrArg₂ (·+·) (sum_incoming H (T:=D.tangentSupport E) (fun _ h => .inr (.inl h)) ho d)
    (sum_incoming _ (T:=D.tangentSupport E) (fun _ h => .inr (.inr h)) (euler_off _ _) d)

variable {D E H}

theorem Crossing.derivative (h : Crossing x y W l D) (k : Crossing x y W l E)
    (he : 0 ∈ lowerBounds E.support.set) (hv : ∀ᶠ u in l,0 ≤ (W u).re)
    (ho : ∀ t ∉ D.support.set,H t = 0)
    (ht : Support.Transitions l U f D.support (tangentAt D E H x y W)) :
    Support.Transitions l U f (D.tangentSupport E) (incomingTerm y W (D.tangentCoeff E H)) := by
  intro d
  rw [incoming_tangent D E H ho]
  have hu := (ht d).add (h.euler k he hv d)
  simp only [tangentAt,Finset.sum_add_distrib,← Finset.sum_mul,sub_add_eq_sub_sub,sub_add_sub_cancel] at hu
  rw [sub_add_eq_sub_sub]; exact hu

end Hilbert16.Transfer.Tree

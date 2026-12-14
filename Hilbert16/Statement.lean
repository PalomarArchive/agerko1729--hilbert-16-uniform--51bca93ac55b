module

public import Dulac.Trajectory
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Theorem A, §1.1

A cycle is a geometric orbit image in the whole plane. Both polynomials
are unrestricted apart from their total degrees. The extended cardinal
is infinite for an infinite set of images.
-/

namespace Hilbert16

open Dulac

/-- The Hilbert number from §1.1, including the value ∞. -/
noncomputable def H (d : ℕ) : ℕ∞ :=
  ⨆ (P : Poly) (Q : Poly) (_ : P.totalDegree ≤ d) (_ : Q.totalDegree ≤ d),
    (limitCycles (field P Q)).encard

def DegreeBound (d B : ℕ) : Prop :=
  ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
    (limitCycles (field P Q)).encard ≤ B

/-- The statement to prove. The integer B is chosen before the field. -/
def TheoremA : Prop := ∀ d : ℕ, 1 ≤ d → ∃ B : ℕ, DegreeBound d B

theorem H_le_iff (d B : ℕ) : H d ≤ B ↔ DegreeBound d B := by
  simp only [H, iSup_le_iff, DegreeBound]

theorem finite_iff_degreeBound (d : ℕ) : H d < ⊤ ↔ ∃ B : ℕ, DegreeBound d B := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp h.ne
    exact ⟨B, (H_le_iff _ _).mp hB.ge⟩
  · rintro ⟨B, hB⟩
    exact ((H_le_iff _ _).mpr hB).trans_lt (ENat.natCast_lt_top B)

theorem theoremA_iff : TheoremA ↔ ∀ d : ℕ, 1 ≤ d → H d < ⊤ := by
  simp only [TheoremA, finite_iff_degreeBound]

theorem H_mono : Monotone H := by
  intro d e h
  unfold H
  refine iSup_le fun P => iSup_le fun Q => iSup_le fun hp => iSup_le fun hq => ?_
  exact le_iSup_of_le P (le_iSup_of_le Q (le_iSup_of_le (hp.trans h) (le_iSup_of_le (hq.trans h) le_rfl)))

theorem TheoremA.dulac (h : TheoremA) : DulacFiniteness := by
  intro P Q
  obtain ⟨B, hb⟩ := h (max 1 (max P.totalDegree Q.totalDegree)) (le_max_left _ _)
  exact Set.finite_of_encard_le_coe (hb P Q ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)))

end Hilbert16

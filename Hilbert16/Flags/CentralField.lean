module

public import Hilbert16.Flags.CentralBranch

@[expose] public section

/-! Equality of every field along the central branch below
the current row. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
local notation "X" => Point n Y
local notation "Ω" => X → ℂ

namespace Panels
variable {v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ}

def Central (v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ) :
    {q : ℕ} → Tree n Y q → Tree n Y q → Prop
  | 0,_,_ => True
  | q+1,D,E => (E.next 0).root = v q (D.next 0).root ∧ Central v (D.next 0) (E.next 0)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem Central.branch (h : Central v D E) (he : E.root = v q D.root) {k : ℕ} (hk : k ≤ q) :
    (E.centralBranch k).root = v k (D.centralBranch k).root := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k; rwa [Tree.centralBranch_self,Tree.centralBranch_self]
  | succ q ih =>
    by_cases ha : k=q+1
    · subst k; rwa [Tree.centralBranch_self,Tree.centralBranch_self]
    have ht : k ≤ q := by omega
    rw [Tree.centralBranch_step _ ht,Tree.centralBranch_step _ ht]
    exact ih h.2 h.1 ht

end Panels

end Hilbert16.Flags

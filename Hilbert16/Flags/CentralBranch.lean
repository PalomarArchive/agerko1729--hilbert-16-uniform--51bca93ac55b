module

public import Hilbert16.Flags.PanelRing
public import Hilbert16.Flags.CenterTrace

@[expose] public section

/-! Index the central rows by the depth remaining in
the expansion. The terminal row has depth zero. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
local notation "U" => Complex.re ∘ W


def centralBranch (k : ℕ) : {q : ℕ} → Tree n Y q → Tree n Y k
  | 0,D => if h : 0=k then h ▸ D else 0
  | q+1,D => if h : q+1=k then h ▸ D else centralBranch k (D.next 0)

@[simp] theorem centralBranch_self (V : Tree n Y q) : V.centralBranch q = V := by
  cases q <;> simp [centralBranch]

variable {k : ℕ}

theorem centralBranch_step (D : Tree n Y (q+1)) (h : k ≤ q) :
    D.centralBranch k = (D.next 0).centralBranch k := by
  rw [centralBranch,dite_eq_right (by omega)]

theorem centralBranch_next (V : Tree n Y q) (h : k+1 ≤ q) :
    (V.centralBranch (k+1)).next 0 = V.centralBranch k := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [centralBranch_step V (show k ≤ q by omega)]
    by_cases he : k = q
    · subst k;rw [centralBranch_self,centralBranch_self]
    rw [centralBranch_step V (show k+1 ≤ q by omega)]
    exact ih _ (by omega)

theorem centralBranch_root (V : Tree n Y q) (h : k ≤ q) :
    (V.centralBranch k).root = V.rows (List.replicate (q-k) 0) := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k;rw [centralBranch_self];cases V;rfl
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rw [centralBranch_self,Nat.sub_self];cases V;rfl
    rw [centralBranch_step V (by omega),show q+1-k = (q-k)+1 by omega,List.replicate_succ,rows_cons]
    exact ih _ (by omega)

theorem centralBranch_row (V : Tree n Y (n+1)) (i : Fin (n+1)) :
    (V.centralBranch (i.val+1)).root = V.centerRow i := by
  rw [centralBranch_root V i.isLt,centerRow,Nat.add_sub_add_right]

theorem centralBranch_value (V : Tree n Y q) (h : k ≤ q) :
    (V.centralBranch k).centerValue = V.centerValue := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k;rw [centralBranch_self]
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rw [centralBranch_self]
    rw [centralBranch_step V (by omega),ih _ (by omega)];rfl

theorem Clean.branch (h : V.Clean) (hk : k ≤ q) : (V.centralBranch k).Clean := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k;rwa [centralBranch_self]
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rwa [centralBranch_self]
    rw [centralBranch_step V (by omega)]
    exact ih h.2 (by omega)

theorem branch_fits [NormedAddCommGroup Y] [NormedSpace ℂ Y] {P : Panels n Y}
    (h : P.Fits J V) (hk : k ≤ q) : P.Fits J (V.centralBranch k) := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k;rwa [centralBranch_self]
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rwa [centralBranch_self]
    rw [centralBranch_step V (by omega)]
    exact ih (h.next 0) (by omega)

end Hilbert16.Transfer.Tree

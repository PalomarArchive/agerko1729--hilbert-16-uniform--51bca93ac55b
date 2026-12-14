module

public import Hilbert16.Flags.CrossOperation
public import Hilbert16.Flags.Settle

@[expose] public section

/-! A collection of transition tests for each level of a
coefficient tree. Every occurrence of a function on the
same level must be interpreted in the indicated algebra. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
local notation "X" => Point n Y
local notation "Ω" => X → ℂ

structure Junction (n : ℕ) (Y : Type) where
  ι : Type
  l : Filter ι
  phase : ι → ℂ
  large : Tendsto (Complex.re ∘ phase) l atTop
  before : ι → Point n Y
  after : ι → Point n Y

def Junction.crosses (p : Junction n Y) (D : Tree n Y (q+1)) :=
  Tree.Crossing p.before p.after p.phase p.l D

structure Panels (n : ℕ) (Y : Type) where
  casesAt : ℕ → Set (Junction n Y)
  fields : ℕ → Subring (Point n Y → ℂ)
  scalar : ∀ q (z : ℂ),(fun _ => z) ∈ fields q

namespace Panels
variable (P : Panels n Y)

def Checked : {q : ℕ} → Tree n Y q → Prop
  | 0,D => D.root ∈ P.fields 0
  | q+1,D => D.root ∈ P.fields (q+1) ∧ (∀ p ∈ P.casesAt q,p.crosses D) ∧ ∀ t, Checked (D.next t)

structure Fits (J : Set Y) (D : Tree n Y q) : Prop where
  legal : D.Legal J
  checked : P.Checked D

variable {P}

theorem Fits.root (h : P.Fits J D) : D.root ∈ P.fields q := by
  cases q with
  | zero => exact h.checked
  | succ q => exact h.checked.1

theorem Fits.next {D : Tree n Y (q+1)} (h : P.Fits J D) (t : ℝ) : P.Fits J (D.next t) :=
  ⟨h.legal.unroll.2 t,h.checked.2.2 t⟩

theorem Fits.restrict {K : Set Y} (h : P.Fits J D) (hk : K ⊆ J) : P.Fits K D :=
  ⟨h.legal.restrict hk,h.checked⟩

theorem Fits.sum {I : Type*} (s : Finset I) {D : I → Tree n Y q} (h : ∀ i ∈ s,P.Fits J (D i)) :
    P.Fits J (Tree.sum s D) := by
  induction q
  all_goals
    have hr := (P.fields _).sum_mem (t:=s) (fun i hi => (h i hi).root)
    rw [← Tree.sum_root] at hr
    refine ⟨Tree.legal_sum s (fun i hi => (h i hi).legal),?_⟩
  case zero => exact hr
  case succ q ih =>
    exact ⟨hr,fun p hp => Tree.Crossing.sum s (fun i hi => (h i hi).legal) (fun i hi => (h i hi).checked.2.1 p hp),
      fun t => (ih (fun i hi => (h i hi).next t)).checked⟩

theorem Fits.plus (h : P.Fits J D) (k : P.Fits J E) : P.Fits J (D.plus E) :=
  Fits.sum _ (by intro i _;cases i <;> assumption)

theorem Fits.product (h : P.Fits J D) (k : P.Fits J E) : P.Fits J (D.product E) := by
  induction q
  all_goals
    have hr := (P.fields _).mul_mem h.root k.root
    rw [← Tree.product_root] at hr
    refine ⟨h.legal.product k.legal,?_⟩
  case zero => exact hr
  case succ q ih =>
    exact ⟨hr,fun p hp => Tree.Crossing.product (h.checked.2.1 p hp) (k.checked.2.1 p hp)
      (p.large.eventually_ge_atTop 0),fun t => (Fits.sum (D.support.pairs E.support t)
      (fun u _ => ih (h.next u.1) (k.next u.2))).checked⟩

end Panels

end Hilbert16.Flags

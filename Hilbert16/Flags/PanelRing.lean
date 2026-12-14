module

public import Hilbert16.Flags.Panels

@[expose] public section

/-! The fields represented by admissible trees form a ring
at each level, before any selection of coefficient trees. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
local notation "X" => Point n Y
local notation "Ω" => X → ℂ

namespace Panels
variable {P : Panels n Y}

theorem Fits.zero : P.Fits J (0 : Tree n Y q) := by
  refine ⟨Tree.legal_zero J,?_⟩
  induction q with
  | zero =>
    change Tree.root (0:Tree n Y 0) ∈ _
    rw [Tree.zero_root];exact (P.fields 0).zero_mem
  | succ q ih =>
    rw [Tree.zero_step]
    refine ⟨(P.fields _).zero_mem,fun p _ d => ?_,fun _ => ih⟩
    change Expansion.Estimate _ _ (_ - ∑ t ∈ (0:Support).cut d,_) _
    rw [Support.zero_cut,Finset.sum_empty,sub_zero]
    exact ⟨0,.of_forall fun _ => by simp [Tree.root,Real.exp_nonneg]⟩

def constant (n : ℕ) (Y : Type) (z : ℂ) : (q : ℕ) → Tree n Y q
  | 0 => .tip fun _ => z
  | k+1 => (constant n Y z k).lift

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
@[simp] theorem constant_root (z : ℂ) : (constant n Y z q).root = fun _ => z := by
  induction q with
  | zero => rfl
  | succ _ ih => exact ih

theorem Fits.constant (z : ℂ) : P.Fits J (Panels.constant n Y z q) := by
  induction q with
  | zero => exact ⟨fun _ _ _ => analyticAt_const,P.scalar _ _⟩
  | succ q ih =>
    refine ⟨ih.legal.lift,by rw [constant_root]; exact P.scalar _ _,fun p _ => ?_,fun t => ?_⟩
    · let D := Panels.constant n Y z q
      change Tree.Released p.after p.phase p.l D.lift (D.root ∘ p.before)
      have he : D.root ∘ p.before = D.root ∘ p.after := by rw [constant_root];rfl
      rw [he]
      refine Tree.Released.lift ?_
      rw [constant_root]
      exact .bounded (.of_forall fun _ => show ‖z‖ ≤ ‖z‖ from le_rfl) (p.large.eventually_ge_atTop 0)
    change P.Checked (if t = 0 then _ else 0)
    split
    · exact ih.checked
    exact (Fits.zero (J:=J)).checked

def ring (P : Panels n Y) (J : Set Y) (q : ℕ) : Subring Ω where
  carrier := {f | ∃ D : Tree n Y q,P.Fits J D ∧ D.root = f}
  zero_mem' := ⟨0,Fits.zero,Tree.zero_root⟩
  one_mem' := ⟨constant n Y 1 q,Fits.constant 1,constant_root 1⟩
  add_mem' := by
    rintro f g ⟨D,h,rfl⟩ ⟨E,k,rfl⟩
    exact ⟨_,h.plus k,Tree.plus_root ..⟩
  mul_mem' := by
    rintro f g ⟨D,h,rfl⟩ ⟨E,k,rfl⟩
    exact ⟨_,h.product k,Tree.product_root ..⟩
  neg_mem' := by
    rintro f ⟨D,h,rfl⟩
    refine ⟨_,(Fits.constant (-1)).product h,?_⟩
    rw [Tree.product_root,constant_root]
    ext; simp

theorem Fits.mem (h : P.Fits J D) : D.root ∈ P.ring J q := ⟨D,h,rfl⟩

end Panels

end Hilbert16.Flags

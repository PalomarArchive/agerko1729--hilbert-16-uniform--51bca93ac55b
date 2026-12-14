module

public import Hilbert16.Flags.PanelStep

@[expose] public section

/-! The subring with nonnegative charges at the current
layer. Negative exponents on lower layers are allowed. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
local notation "X" => Point n Y
local notation "Ω" => X → ℂ

namespace Panels
variable {P : Panels n Y} {F : Point n Y → ℂ}

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem PositiveRow.of_clean (h : D.Clean) : PositiveRow D := by
  cases q with
  | zero => trivial
  | succ q => exact h.1

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem PositiveRow.sum {I : Type*} (s : Finset I) {D : I → Tree n Y q}
    (h : ∀ i ∈ s,PositiveRow (D i)) : PositiveRow (Tree.sum s D) := by
  cases q with
  | zero => trivial
  | succ q =>
    intro t ht
    obtain ⟨i,hi,hv⟩ := (Support.mem_unions _ _ _).mp ht
    exact h i hi hv

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem PositiveRow.product (h : PositiveRow D) (k : PositiveRow E) : PositiveRow (D.product E) := by
  cases q with
  | zero => trivial
  | succ q =>
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact add_nonneg (h hu) (k hv)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem PositiveRow.constant (z : ℂ) : PositiveRow (Panels.constant n Y z q) := by
  cases q with
  | zero => trivial
  | succ q => rintro t rfl;exact le_rfl

def uncharged (P : Panels n Y) (J : Set Y) (q : ℕ) : Subring Ω where
  carrier := {f | ∃ D : Tree n Y q,P.Fits J D ∧ PositiveRow D ∧ D.root = f}
  zero_mem' := ⟨0,Fits.zero,PositiveRow.of_clean Tree.clean_zero,Tree.zero_root⟩
  one_mem' := ⟨constant n Y 1 q,Fits.constant 1,PositiveRow.constant _,constant_root 1⟩
  add_mem' := by
    rintro f g ⟨D,h,u,rfl⟩ ⟨E,k,v,rfl⟩
    exact ⟨_,h.plus k,PositiveRow.sum _ (by intro i _;cases i <;> assumption),Tree.plus_root ..⟩
  mul_mem' := by
    rintro f g ⟨D,h,u,rfl⟩ ⟨E,k,v,rfl⟩
    exact ⟨_,h.product k,u.product v,Tree.product_root ..⟩
  neg_mem' := by
    rintro f ⟨D,h,u,rfl⟩
    refine ⟨_,(Fits.constant (-1)).product h,(PositiveRow.constant _).product u,?_⟩
    rw [Tree.product_root,constant_root]
    ext; simp

lemma Fits.uncharged (h : P.Fits J D) (hc : D.Clean) : D.root ∈ P.uncharged J q :=
  ⟨D,h,.of_clean hc,rfl⟩

theorem Transports.uncharged {Q : Panels n Y} {K : Set Y} (h : P.Transports Q J K q) :
    P.uncharged J q ≤ Q.uncharged K q := by
  rintro _ ⟨D,hD,hd,rfl⟩
  obtain ⟨E,hE,he,hv,_⟩ := h D hD
  exact ⟨E,hE,hv hd,he⟩

theorem uncharged_fields (P : Panels n Y) (J : Set Y) (q : ℕ) :
    P.uncharged J q ≤ P.fields q := by
  rintro _ ⟨D,hD,_,rfl⟩;exact hD.root

end Panels

end Hilbert16.Flags

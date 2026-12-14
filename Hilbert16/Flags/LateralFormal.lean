module

public import Hilbert16.Flags.RawConvolution

@[expose] public section

/-!
# Formal reading of the two lateral arrays

Each formal projection retains the coefficients from just one side.
The global null condition of a path budget requires both projections.
A physical reading agrees at the first surviving coefficient, while
subsequent coefficients may differ.
-/

noncomputable section
open Function Set
namespace Hilbert16.Transfer.Tree
open Flags
variable {n q : ℕ} {Y : Type} (σ : Bool)

/-- Keep one side of every terminal pair. This is a formal operation
and need not preserve the collar estimates of a transfer. -/
def selectSide : {q : ℕ} → Tree n Y q → Tree n Y q
  | 0,D => .tip (D.values σ)
  | _+1,D => .step D.root D.support (fun t => selectSide (D.next t))

@[simp] lemma selectSide_array (D : Tree n Y q) (w : List ℝ) :
    (D.selectSide σ).array w = D.sideArray σ w := by
  induction D generalizing w with
  | pair => cases w <;> rfl
  | step V S H ih =>
    cases w with
    | nil => rfl
    | cons t w => exact ih t w

@[simp] lemma selectSide_zero : (0 : Tree n Y q).selectSide σ = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change step 0 0 (fun _ => selectSide σ (0 : Tree n Y q)) = _
    rw [ih]; rfl

lemma selectSide_sum {I : Type*} (s : Finset I) (D : I → Tree n Y q) :
    (sum s D).selectSide σ = sum s (fun i => (D i).selectSide σ) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change step _ _ (fun t => selectSide σ (sum s (fun i => (D i).next t))) = _
    simp_rw [ih]; rfl

lemma selectSide_product (D E : Tree n Y q) :
    (D.product E).selectSide σ = (D.selectSide σ).product (E.selectSide σ) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change step _ _ (fun t => selectSide σ (sum (D.support.pairs E.support t)
      (fun p => (D.next p.1).product (E.next p.2)))) = _
    simp_rw [selectSide_sum,ih]; rfl

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {D E : Tree n Y q}
  {R : Type*} [CommRing R] (φ : Read J R)

theorem Legal.selectSide (h : D.Legal J) : (D.selectSide σ).Legal J := by
  induction D with
  | pair => exact fun _ => h σ
  | step V S H ih =>
    refine ⟨fun t ht => ?_,fun t => ih t (h.2 t)⟩
    change (H t).selectSide σ = 0
    rw [h.1 _ ht,selectSide_zero]

def formalSide (D : Tree n Y q) := (D.selectSide σ).formal φ

theorem formalSide_array (h : D.Legal J) (w : List ℝ) :
    (D.formalSide σ φ).array w = φ.map (D.sideArray σ w) := by
  rw [formalSide,formal_array _ (h.selectSide _),selectSide_array]

theorem formalSide_true (h : D.Legal J) : D.formalSide true φ = D.formal φ := by
  refine Series.ext fun e => ?_
  rw [← Series.array_toList,formalSide_array _ _ h,formal_coeff _ h]

theorem formalSide_product (h : D.Legal J) (k : E.Legal J) :
    (D.product E).formalSide σ φ = D.formalSide σ φ * E.formalSide σ φ := by
  unfold formalSide
  rw [selectSide_product,formal_product φ (h.selectSide σ) (k.selectSide σ)]

theorem formalSide_sum {I : Type*} (s : Finset I) {F : I → Tree n Y q} (h : ∀ i ∈ s,(F i).Legal J) :
    (sum s F).formalSide σ φ = ∑ i ∈ s,(F i).formalSide σ φ := by
  unfold formalSide
  rw [selectSide_sum,formal_sum _ _ (fun i hi => (h i hi).selectSide σ)]

theorem null_iff_sides (h : D.Legal J) : D.Null J ↔ ∀ σ,D.formalSide σ (Read.values J) = 0 := by
  simp only [formalSide,formal_values_zero (h.selectSide _),selectSide_array,Null]
  exact ⟨fun h σ w y hy => h w y hy σ,fun h w y hy σ => h σ w y hy⟩

theorem null_iff_side_germs (h : D.Legal J) (ho : IsOpen J) (hc : IsPreconnected J) {b : Y} (hb : b ∈ J) :
    D.Null J ↔ ∀ σ,D.formalSide σ (Read.germ b hb) = 0 := by
  simp only [formalSide,formal_germ_zero (h.selectSide _) ho hc hb,selectSide_array,Null]
  exact ⟨fun h σ w y hy => h w y hy σ,fun h w y hy σ => h σ w y hy⟩

end Hilbert16.Transfer.Tree

module

public import Hilbert16.Interior.BasePoly
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section

/-!
# Rational coefficients and lower-degree extensions

The quotient by eventual equality is a field. Working in
it keeps the degree estimate valid for arbitrary degenerations
of the leading coefficients.
-/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Base

variable {α X : Type} (F : Setting α X)
abbrev FieldAt := Filter.Germ (F.filter : Filter X) ℂ
abbrev CoeffRing (α : Type) := Polynomial (α → ℂ)
def germ : (X → ℂ) →+* FieldAt F := Filter.Germ.coeRingHom _

theorem germ_eq {z w : X → ℂ} : germ F z = germ F w ↔ ∀ᶠ x in F.filter, z x = w x :=
  Filter.Germ.coe_eq

theorem germ_onto : Function.Surjective (germ F) :=
  fun z => Filter.Germ.inductionOn z fun w => ⟨w,rfl⟩

def sample (p : α) (x : ℝ) : CoeffRing α →+* ℂ :=
  Polynomial.eval₂RingHom (Pi.evalRingHom (fun _ : α => ℂ) p) (x:ℂ)

def read : CoeffRing α →+* (X → ℂ) :=
  RingHom.pi (fun x => sample (F.parameter x) (F.variableAt x))

def lift : CoeffRing α →+* FieldAt F := (germ F).comp (read F)

theorem polynomial_form (q : CoeffRing α) : Form F (read F q) := by
  refine (Form.polynomial F q.natDegree (fun p => q.map (Pi.evalRingHom (fun _ : α => ℂ) p))
    (.of_forall fun _ => Polynomial.natDegree_map_le)).congr (.of_forall fun _ => ?_)
  exact (Polynomial.eval₂_eq_eval_map _).symm

def rational : Subfield (FieldAt F) where
  carrier := {w | ∃ a b, lift F b ≠ 0 ∧ lift F a / lift F b = w}
  zero_mem' := ⟨0,1,by simp,by simp⟩
  one_mem' := ⟨1,1,by simp,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
    refine ⟨a*d+c*b,b*d,by simp [hb,hd],?_⟩
    simp only [map_mul,map_add]
    field_simp
  mul_mem' := by
    rintro _ _ ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
    exact ⟨a*c,b*d,by simp [hb,hd],by simp [div_mul_div_comm]⟩
  neg_mem' := by
    rintro _ ⟨a,b,hb,rfl⟩
    exact ⟨-a,b,hb,by simp [neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a,b,hb,rfl⟩
    by_cases h : lift F a = 0
    · exact ⟨0,1,by simp,by simp [h]⟩
    exact ⟨b,a,h,by simp⟩

theorem lift_mem (q : CoeffRing α) : lift F q ∈ rational F := ⟨q,1,by simp,by simp⟩

theorem rational_form {z : X → ℂ} (h : germ F z ∈ rational F) : Form F z := by
  obtain ⟨a,b,_,hab⟩ := h
  refine ((polynomial_form F a).div (polynomial_form F b)).congr ((germ_eq F).mp ?_)
  exact hab

open IntermediateField

def Algebraic {L : Type} [Field L] (K : Subfield L) (n : ℕ) (z : L) : Prop :=
  ∃ q : Polynomial K, q ≠ 0 ∧ q.natDegree ≤ n ∧ Polynomial.aeval z q = 0

theorem Algebraic.extension {L : Type} [Field L] {K : Subfield L} {n : ℕ} {z w : L}
    (hz : Algebraic K n z) (hw : w ∈ IntermediateField.adjoin K {z}) : Algebraic K n w := by
  obtain ⟨q,hq,hd,he⟩ := hz
  have hi : IsIntegral K z := (show IsAlgebraic K z from ⟨q,hq,he⟩).isIntegral
  let M := IntermediateField.adjoin K {z}
  have : Module.Finite K M := IntermediateField.adjoin.finiteDimensional hi
  let v : M := ⟨w,hw⟩
  refine ⟨minpoly K v,minpoly.ne_zero (IsIntegral.of_finite K v),?_,?_⟩
  · calc
      _ ≤ Module.finrank K M := minpoly.natDegree_le v
      _ = (minpoly K z).natDegree := IntermediateField.adjoin.finrank hi
      _ ≤ _ := (Polynomial.natDegree_le_of_dvd (minpoly.dvd K z he) hq).trans hd
  have hr := congrArg M.val (minpoly.aeval K v)
  rw [← Polynomial.aeval_algHom_apply,map_zero] at hr
  exact hr

end Hilbert16.Interior.Base

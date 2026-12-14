module

public import Hilbert16.Insertion.Fractions

@[expose] public section

/-! Differentiating a fraction restricted to the pivot graph squares
its explicit denominator. Visibility is preserved at the same floor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (C : A.Contacts F m)
  {K : GraphRules} (D : K.Differential) (W : K.WidthRules)
open Scales
variable (h : K.Signed B F) (v : A.rest.X × A.rest.Y) (f : K.Fraction B)

def Fraction.deriv : K.Fraction B :=
  ⟨_,((tangent_leaf C D W h v f.leaf).mul f.denom).add
      ((f.leaf.mul (tangent_leaf C D W h v f.denom)).neg),f.order + f.order,add_nonneg f.nonneg f.nonneg⟩

theorem Signed.embed_analytic {g : B.Scalar} (hg : K.Signed B g) :
    ∀ᶠ z in A.rest.nearby, AnalyticAt ℝ (g ∘ StateGraph.embed C) z := by
  have hr := A.root_contact C
  apply eventually_bind.mpr
  filter_upwards [hr.plan_analytic,hr.plan_goes.eventually hg.differentiated.analytic] with z ha hb
  exact (hb.comp ha).eventually_analyticAt

theorem Fraction.deriv_eq :
    diff (f.read ∘ StateGraph.embed C) v =ᶠ[A.rest.nearby] (Fraction.deriv C D W h v f).read ∘ StateGraph.embed C := by
  let e := StateGraph.embed C
  have he : (f.read ∘ e) * (f.den ∘ e) = f.num ∘ e := by
    funext u; exact div_mul_cancel₀ _ (B.W.pos _ _).ne'
  filter_upwards [tangent_eq C h v f.leaf.signed,tangent_eq C h v f.denom.signed,
    Signed.embed_analytic C f.signed,Signed.embed_analytic C f.denom.signed] with z h₁ h₂ ha hb
  have ht := congrArg (fun g => diff g v z) he
  rw [diff,fderiv_mul ha.differentiableAt hb.differentiableAt,add_apply,smul_apply,smul_apply] at ht
  change f.read (e z) * diff (f.den ∘ e) v z + f.den (e z) * diff (f.read ∘ e) v z = diff (f.num ∘ e) v z at ht
  rw [h₁,h₂] at ht
  change _ = (tangent C v f.num (e z) * f.den (e z) + -(f.num (e z) * tangent C v f.den (e z))) /
    B.W.monomial (f.order+f.order) (e z)
  rw [B.W.add,Pi.mul_apply]
  have hn : f.den (e z) ≠ 0 := (B.W.pos _ _).ne'
  change f.num (e z) / f.den (e z) * tangent C v f.den (e z) +
    f.den (e z) * diff (f.read ∘ e) v z = tangent C v f.num (e z) at ht
  rw [eq_div_iff (mul_ne_zero hn hn)]
  field_simp at ht
  linear_combination ht

theorem Fraction.Visible.deriv {ι : Type*} {l : Filter ι} {L : Floor l} {z}
    (hv : f.Visible L z) : (Fraction.deriv C D W h v f).Visible L z :=
  Fraction.Visible.of_add L z hv hv

end Hilbert16.Insertion.GraphRules

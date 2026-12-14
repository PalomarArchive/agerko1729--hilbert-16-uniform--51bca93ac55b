module

public import Hilbert16.Interior.BaseFinite

@[expose] public section

/-!
# Nested algebraic operations on a scalar base

Algebraic roots may themselves be used as coefficients.
All field operations and finite branching preserve the
preparation criterion.
-/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Base

variable {α X : Type} (F : Setting α X)

abbrev closure := algebraicClosure (K F) (FieldAt F)
def ring : Subring (X → ℂ) := ((closure F).toSubfield.toSubring).comap (germ F)

theorem integral_iff (u : X → ℂ) : u ∈ ring F ↔ IsIntegral (K F) (germ F u) := by
  change germ F u ∈ closure F ↔ _
  exact mem_algebraicClosure_iff.trans ⟨IsAlgebraic.isIntegral,IsIntegral.isAlgebraic⟩

theorem mem_form {u : X → ℂ} (h : u ∈ ring F) : Form F u := by
  obtain ⟨q,hq,he⟩ := ((integral_iff F u).mp h).isAlgebraic
  exact algebraic_form F q.natDegree ⟨q,hq,le_rfl,he⟩

theorem read_mem (q : CoeffRing α) : read F q ∈ ring F :=
  (closure F).algebraMap_mem ⟨lift F q,lift_mem F q⟩

theorem parameter_mem (a : α → ℂ) : (fun x => a (F.parameter x)) ∈ ring F := by
  convert read_mem F (Polynomial.C a) using 1
  ext x
  simp [read,sample]

theorem variable_mem : (fun x => (F.variableAt x:ℂ)) ∈ ring F := by
  convert read_mem F Polynomial.X using 1
  ext x
  simp [read,sample]

variable {F} {u v : X → ℂ}

theorem congr_mem (hu : u ∈ ring F) (he : ∀ᶠ x in F.filter, u x = v x) : v ∈ ring F := by
  rw [integral_iff,← (germ_eq F).mpr he,← integral_iff]
  exact hu

theorem branch_mem {ι : Type} [Finite ι] {u : ι → X → ℂ} (h : ∀ i, u i ∈ ring F)
    (he : ∀ᶠ x in F.filter, ∃ i, u i x = v x) : v ∈ ring F := by
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact congr_mem (h i) hi

theorem inv_mem (h : u ∈ ring F) : u⁻¹ ∈ ring F := (closure F).inv_mem h

theorem div_mem (h : u ∈ ring F) (k : v ∈ ring F) : u/v ∈ ring F := (closure F).div_mem h k

theorem of_pow {n : ℕ} (hn : 0 < n) (h : u^n ∈ ring F) : u ∈ ring F := by
  apply (integral_iff F _).mpr
  apply IsIntegral.of_pow hn
  rw [← map_pow]
  exact (integral_iff F _).mp h

open Scalar

theorem roots_mem {m : ℕ} {a : X → Coeff m} (ha : ∀ i, (fun x => a x i) ∈ ring F)
    (hn : ∀ᶠ x in F.filter, a x ≠ 0) (hz : ∀ᶠ x in F.filter, poly (a x) (u x) = 0) : u ∈ ring F := by
  let M := closure F
  let c : Fin (m+1) → M := fun i => ⟨germ F (fun x => a x i),ha i⟩
  let q := ∑ i, Polynomial.C (c i)*Polynomial.X^i.val
  have hq : q ≠ 0 := by
    intro h
    have he (i : Fin (m+1)) : c i = 0 := by
      have he := congrArg (fun p : Polynomial M => p.coeff i.val) h
      simpa [q,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Fin.val_inj] using he
    have he' (i : Fin (m+1)) : ∀ᶠ x in F.filter, a x i = 0 :=
      (germ_eq F).mp (congrArg Subtype.val (he i))
    obtain ⟨_,hn,he'⟩ := (hn.and (eventually_all.mpr he')).exists
    exact hn (funext he')
  have he : (fun x => poly (a x) (u x)) = ∑ i : Fin (m+1), (fun x => a x i)*u^i.val := by
    ext x
    simp [poly,Finset.sum_apply]
  have h₀ : germ F (fun x => poly (a x) (u x)) = 0 := (germ_eq F).mpr hz
  simp only [he,map_sum,map_mul,map_pow] at h₀
  have hi : IsAlgebraic M (germ F u) := by
    refine ⟨q,hq,?_⟩
    simp only [q,map_sum,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    exact h₀
  exact (integral_iff F _).mpr (isIntegral_trans (germ F u) hi.isIntegral)

end Hilbert16.Interior.Base

module

public import Hilbert16.Interior.PoleFactor

@[expose] public section

/-! # Recording translated jets together with a pole list -/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Poles
open Scalar Base

variable {α X : Type} {F : Setting α X} {m : ℕ}

theorem shift_mem {a : X → Coeff m} {u : X → ℂ} (ha : ∀ i, (fun x => a x i) ∈ ring F)
    (hu : u ∈ ring F) (j : Fin (m+1)) : (fun x => shift (a x) (u x) j) ∈ ring F := by
  have he : (fun x => shift (a x) (u x) j) =
      ∑ i : Fin (m+1), (fun x => a x i)*(i.val.choose j.val : X → ℂ)*u^(i.val-j.val) := by
    ext x
    simp [shift,Finset.sum_apply]
  rw [he]
  exact (ring F).sum_mem fun i _ =>
    (ring F).mul_mem ((ring F).mul_mem (ha i) (natCast_mem _ _)) ((ring F).pow_mem hu _)

theorem analytic_project {ι : Type} [Fintype ι] {a : ℝ → ι → ℂ} {x : ℝ}
    (h : AnalyticAt ℝ a x) (i : ι) : AnalyticAt ℝ (fun y => a y i) x :=
  ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).analyticAt _).comp h

theorem analytic_shift {a : ℝ → Coeff m} {z : ℝ → ℂ} {x : ℝ} (ha : AnalyticAt ℝ a x)
    (hz : AnalyticAt ℝ z x) (i : Fin (m+1)) : AnalyticAt ℝ (fun t => shift (a t) (z t) i) x := by
  unfold shift
  apply Finset.analyticAt_fun_sum
  exact fun j _ => ((analytic_project ha j).mul analyticAt_const).mul (hz.pow _)

theorem analytic_poly {a : ℝ → Coeff m} {x : ℝ} (ha : AnalyticAt ℝ a x) (y : ℂ) :
    AnalyticAt ℝ (fun t => poly (a t) y) x :=
  Finset.analyticAt_fun_sum _ fun i _ => (analytic_project ha i).mul analyticAt_const

theorem analytic_product {a b : ℝ → Coeff m} {x : ℝ} (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) (y : ℂ) (k : Fin (m+1)) :
    AnalyticAt ℝ (fun t => a t k * ∏ i : Fin k.val, (y-b t (index k i))) x :=
  (analytic_project ha k).mul (Finset.analyticAt_fun_prod _
    fun i _ => analyticAt_const.sub (analytic_project hb (index k i)))

inductive Slot (m : ℕ)
  | coeff (i : Fin (m+1))
  | root (i : Fin (m+1))
  | jet (i j : Fin (m+1))
  deriving Fintype

abbrev Tuple (m : ℕ) := Slot m → ℂ
def slots (a b : Coeff m) : Tuple m
  | .coeff i => a i
  | .root i => b i
  | .jet i j => shift a (b i) j

def Tuple.coeffs (t : Tuple m) (i) := t (.coeff i)
def Tuple.roots (t : Tuple m) (i) := t (.root i)

def Valid (a : Coeff m) (t : Tuple m) (k : Option (Fin (m+1))) :=
  t = slots a t.roots ∧ match k with
  | none => a = 0 ∧ t.roots = 0
  | some n => ListAt a t.roots n

theorem Valid.exists (a : Coeff m) : ∃ t k, Valid a t k := by
  by_cases h : a = 0
  · exact ⟨slots a 0,none,rfl,h,rfl⟩
  obtain ⟨b,k,hk⟩ := factorization h
  exact ⟨slots a b,some k,rfl,hk⟩

def Relations (R : α → ℝ → Coeff m → Prop) (p : α) (x : ℝ) (t : Tuple m) :=
  R p x t.coeffs ∧ ∃ k, Valid t.coeffs t k

def AlgebraicData {ι : Type} (R : α → ℝ → (ι → ℂ) → Prop) :=
  ∀ {X : Type} (F : Setting α X) (z : X → ι → ℂ),
    (∀ᶠ x in F.filter, R (F.parameter x) (F.variableAt x) (z x)) → ∀ i, (fun x => z x i) ∈ ring F

theorem AlgebraicData.cover {ι : Type} [Fintype ι] {R : α → ℝ → (ι → ℂ) → Prop}
    (h : AlgebraicData R) {ε : ℝ} (he : 0 < ε) : Covered R ε :=
  covered R he fun F z hz i => mem_form F (h F z hz i)

theorem AlgebraicData.relations {R : α → ℝ → Coeff m → Prop} (h : AlgebraicData R) :
    AlgebraicData (Relations R) := by
  intro X F t ht
  let a := fun x => Tuple.coeffs (t x)
  let b := fun x => Tuple.roots (t x)
  have ha := h F a (ht.mono fun _ h => h.1)
  obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp (ht.mono fun _ h => h.2)
  have hb (i) : (fun x => b x i) ∈ ring F := by
    cases k with
    | none => exact congr_mem (ring F).zero_mem (hk.mono fun _ h => (congrFun h.2.2 i).symm)
    | some k => exact roots ha (hk.mono fun _ h => ⟨k,h.2⟩) i
  intro i
  cases i with
  | coeff i => exact ha i
  | root i => exact hb i
  | jet i j => exact congr_mem (shift_mem ha (hb i) j) (hk.mono fun _ h => (congrFun h.1 (.jet i j)).symm)

end Hilbert16.Interior.Poles


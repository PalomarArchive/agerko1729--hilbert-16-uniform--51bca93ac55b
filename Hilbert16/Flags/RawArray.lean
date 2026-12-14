module

public import Hilbert16.Flags.CertifiedProduct
public import Hilbert16.Flags.Paired
public import Hilbert16.Flags.Germ

@[expose] public section

/-!
# Formal arrays of actual coefficient trees

The same formulas apply with leaves read as analytic germs
at one ordinary point or as functions on the common domain.
-/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Transfer
open Flags Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {R : Type*} [CommRing R]

structure Read (J : Set Y) (R : Type*) [CommRing R] where
  map : (Y → ℂ) → R
  zero : map 0 = 0
  add : ∀ {f g}, AnalyticOnNhd ℂ f J → AnalyticOnNhd ℂ g J → map (f+g) = map f + map g
  mul : ∀ {f g}, AnalyticOnNhd ℂ f J → AnalyticOnNhd ℂ g J → map (f*g) = map f * map g

def Read.values (J : Set Y) : Read J (J → ℂ) where
  map f y := f y
  zero := rfl
  add _ _ := rfl
  mul _ _ := rfl

def Read.germ (b : Y) (hb : b ∈ J) : Read J (AnalyticGerm ℂ ℂ b) where
  map f := if h : AnalyticAt ℂ f b then AnalyticGerm.of f h else 0
  zero := by rw [dite_eq_left (show AnalyticAt ℂ (0 : Y → ℂ) b from analyticAt_const)]; rfl
  add h k := by
    simp only [dite_eq_left (h _ hb),dite_eq_left (k _ hb),dite_eq_left ((h _ hb).add (k _ hb))]
    rfl
  mul h k := by
    simp only [dite_eq_left (h _ hb),dite_eq_left (k _ hb),dite_eq_left ((h _ hb).mul (k _ hb))]
    rfl

variable (φ : Read J R)

theorem Read.sum {I : Type*} {F : I → Y → ℂ} (s : Finset I) (h : ∀ i ∈ s, AnalyticOnNhd ℂ (F i) J) :
    φ.map (∑ i ∈ s, F i) = ∑ i ∈ s, φ.map (F i) := by
  induction s using Finset.induction with
  | empty => exact φ.zero
  | @insert i s hi ih =>
    have h' (j) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,φ.add (h i (by simp))
      (fun y hy => Finset.analyticAt_sum _ fun j hj => h' j hj y hy),ih h']

namespace Tree
variable {D : Tree n Y q}

section
variable (σ : Bool)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem sideArray_next (D : Tree n Y (q+1)) (t : ℝ) (w : List ℝ) :
    D.sideArray σ (t::w) = (D.next t).sideArray σ w := by cases D; rfl

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem sideArray_wrong {w : List ℝ} (h : w.length ≠ q) : D.sideArray σ w = 0 := by
  induction D generalizing w with
  | pair F => cases w <;> simp_all [sideArray]
  | step V S H ih =>
    cases w with
    | nil => rfl
    | cons t w => exact ih t (by simpa using h)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem sum_sideArray {I : Type*} (s : Finset I) (F : I → Tree n Y q) (w : List ℝ) :
    (sum s F).sideArray σ w = ∑ i ∈ s, (F i).sideArray σ w := by
  induction q generalizing w with
  | zero =>
    cases w with
    | nil =>
      exact Finset.sum_congr rfl fun i _ => by cases F i; rfl
    | cons t w => simp [sideArray_wrong]
  | succ q ih =>
    cases w with
    | nil => simp [sideArray_wrong]
    | cons t w => simpa only [sideArray_next,sum,next] using ih (fun i => (F i).next t) w

theorem Legal.analytic_sideArray (h : D.Legal J) (w : List ℝ) : AnalyticOnNhd ℂ (D.sideArray σ w) J := by
  induction D generalizing w with
  | pair F => cases w with
    | nil => exact h σ
    | cons _ _ => exact fun _ _ => analyticAt_const
  | step V S H ih => cases w with
    | nil => exact fun _ _ => analyticAt_const
    | cons t w => exact ih t (h.2 t) w

end

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem array_next (D : Tree n Y (q+1)) (t : ℝ) (w : List ℝ) :
    D.array (t::w) = (D.next t).array w := by cases D; rfl

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem array_wrong {w : List ℝ} (h : w.length ≠ q) : D.array w = 0 := by
  induction D generalizing w with
  | pair F => cases w <;> simp_all [array,sideArray]
  | step V S H ih =>
    cases w with
    | nil => rfl
    | cons t w => exact ih t (by simpa using h)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem sum_array {I : Type*} (s : Finset I) (F : I → Tree n Y q) (w : List ℝ) :
    (sum s F).array w = ∑ i ∈ s, (F i).array w := by
  induction q generalizing w with
  | zero =>
    cases w with
    | nil =>
      exact Finset.sum_congr rfl fun i _ => by cases F i; rfl
    | cons t w => simp [array_wrong]
  | succ q ih =>
    cases w with
    | nil => simp [array_wrong]
    | cons t w => simpa only [array_next,sum,next] using ih (fun i => (F i).next t) w

theorem Legal.analytic_array (h : D.Legal J) (w : List ℝ) : AnalyticOnNhd ℂ (D.array w) J := by
  induction D generalizing w with
  | pair F => cases w with
    | nil => exact h true
    | cons _ _ => exact fun _ _ => analyticAt_const
  | step V S H ih => cases w with
    | nil => exact fun _ _ => analyticAt_const
    | cons t w => exact ih t (h.2 t) w

theorem Legal.tree (h : D.Legal J) : TreeSupport (Function.support (fun e : Exponent q => φ.map (D.array e.toList))) := by
  induction D with
  | pair F => trivial
  | step V S H ih =>
    refine ⟨S.finite.mono ?_,fun t => ?_⟩
    · rintro a ⟨e,he,rfl⟩
      by_contra hn
      apply he
      simp [toList_succ,array,sideArray,h.1 _ hn,φ.zero]
    simpa only [fiber,preimage_ofPred_eq,Function.support,toList_cons,array,sideArray] using ih t (h.2 t)

def formal (D : Tree n Y q) : Series q R :=
  if h : D.Legal J then Series.ofCoeff (fun e => φ.map (D.array e.toList)) (h.tree φ) else 0

theorem formal_coeff (h : D.Legal J) (e : Exponent q) :
    (D.formal φ).coeff e = φ.map (D.array e.toList) := by rw [formal,dite_eq_left h]; rfl

theorem formal_array (h : D.Legal J) (w : List ℝ) :
    (D.formal φ).array w = φ.map (D.array w) := by
  by_cases he : w.length = q
  · obtain ⟨e,rfl⟩ := exists_toList he
    rw [Series.array_toList,formal_coeff φ h]
  rw [Series.array_zero_of_length_ne _ _ he,array_wrong he,φ.zero]

@[simp] theorem formal_zero : (0 : Tree n Y q).formal φ = 0 :=
  Series.ext fun e => by rw [formal_coeff φ (legal_zero J),zero_array,φ.zero,Series.coeff_zero]

theorem formal_child {D : Tree n Y (q+1)} (h : D.Legal J) (t : ℝ) :
    (D.formal φ).child t = (D.next t).formal φ := by
  refine Series.ext fun e => ?_
  rw [Series.coeff_child,formal_coeff φ h,toList_cons,array_next,formal_coeff φ (h.unroll.2 _)]

theorem formal_sum {I : Type*} (s : Finset I) {F : I → Tree n Y q} (h : ∀ i ∈ s, (F i).Legal J) :
    (sum s F).formal φ = ∑ i ∈ s, (F i).formal φ := by
  refine Series.ext fun e => ?_
  rw [formal_coeff φ (legal_sum _ h),sum_array,φ.sum s (fun i hi => (h i hi).analytic_array _),Series.coeff_sum]
  exact Finset.sum_congr rfl fun i hi => (formal_coeff φ (h i hi) e).symm

end Tree
end Hilbert16.Transfer

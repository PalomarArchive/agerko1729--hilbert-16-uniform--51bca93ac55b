module

public import Hilbert16.Interior.BridgeArithmetic

@[expose] public section

/-!
# Logarithms and inverse quantities as independent coordinates

The released graph equations are polynomial apart from
exponentials of linear arguments.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge.Code
open Dulac
variable {T : Set Atom} {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem scalar {U : Set ℝ} {f : ℝ → ℝ} (ho : IsOpen U) {d r : Plane → ℝ} {q : Plane →L[ℝ] ℝ}
    (hd : Poly Atom.exponential q d) (hr : Poly Atom.exponential q r)
    (ha : ∀ x ∈ U, HasDerivAt f (d (x,f x)) x)
    (he : ∀ x ∈ U, ∀ y, r (x,y) = 0 ↔ y = f x) : Code T U f := by
  let i := ContinuousLinearMap.id ℝ ℝ
  let c := fun x => d x • i
  have hc : Poly Atom.exponential q c := hd.bilin (ContinuousLinearMap.lsmul ℝ ℝ) (.const i)
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  refine ⟨U,ho,Subset.rfl,⟨⟨Atom.exponential,.exp,space Plane,space ℝ,q,L,fun x => (x,f x),
    fun _ _ => mem_univ _,fun _ _ => rfl,_,(Poly.const i).clmProd hc,?_,r,hr,
    fun x hx => (he _ hx _).mpr rfl,?_,Prod.snd,.linear (ContinuousLinearMap.snd ℝ ℝ ℝ) .var,fun _ _ => rfl⟩⟩⟩
  · intro x hx
    refine (hasFDerivAt_id x).prodMk ((ha x hx).hasFDerivAt.congr_fderiv ?_)
    ext
    simp [c,i,mul_comm]
  intro x hx
  filter_upwards [L.continuous.continuousAt.eventually (ho.mem_nhds hx)] with w hw hs
  exact Prod.ext rfl ((he _ hw _).mp hs)

theorem invert : Code T {x : ℝ | x ≠ 0} (fun x => x⁻¹) := by
  let q : Plane →L[ℝ] ℝ := 0
  let m : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have h₁ : Poly Atom.exponential q Prod.fst := .linear (ContinuousLinearMap.fst ℝ ℝ ℝ) .var
  have h₂ : Poly Atom.exponential q Prod.snd := .linear (ContinuousLinearMap.snd ℝ ℝ ℝ) .var
  refine scalar (isOpen_ne_fun continuous_id continuous_const)
    ((Poly.const 0).sub (h₂.bilin m h₂)) ((h₁.bilin m h₂).sub (.const 1)) ?_ ?_
  · intro x hx
    exact ((hasDerivAt_id' x).inv hx).congr_deriv (by change -1/x^2 = 0-x⁻¹*x⁻¹; ring)
  intro x hx y
  change x ≠ 0 at hx
  change x*y-1 = 0 ↔ y = x⁻¹
  rw [sub_eq_zero,← one_div,eq_div_iff hx,mul_comm]

theorem logarithm : Code T (Ioi 0) Real.log := by
  let q := -ContinuousLinearMap.snd ℝ ℝ ℝ
  have h₁ : Poly Atom.exponential q Prod.fst := .linear (ContinuousLinearMap.fst ℝ ℝ ℝ) .var
  have h₂ : Poly Atom.exponential q (fun w => Real.exp (-w.2)) := .leaf
  refine scalar isOpen_Ioi h₂ ((h₁.bilin (ContinuousLinearMap.lsmul ℝ ℝ) h₂).sub (.const 1)) ?_ ?_
  · intro x hx
    exact (Real.hasDerivAt_log hx.ne').congr_deriv (by simp [Real.exp_neg,Real.exp_log hx])
  intro x hx y
  change x*Real.exp (-y)-1 = 0 ↔ y = Real.log x
  rw [sub_eq_zero,Real.exp_neg,← div_eq_mul_inv,div_eq_one_iff_eq (Real.exp_ne_zero _)]
  exact ⟨fun h => by rw [h,Real.log_exp],fun h => by rw [h,Real.exp_log hx]⟩

variable {U : Set X} {f g : X → ℝ}

theorem inv (hf : Code T U f) (hn : ∀ x ∈ U, f x ≠ 0) : Code T U (fun x => (f x)⁻¹) :=
  invert.comp hf hn

theorem div (hf : Code T U f) (hg : Code T U g) (hn : ∀ x ∈ U, g x ≠ 0) :
    Code T U (fun x => f x/g x) := by simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

theorem log (hf : Code T U f) (hp : ∀ x ∈ U, 0 < f x) : Code T U (fun x => Real.log (f x)) :=
  logarithm.comp hf hp

theorem power (r : ℝ) : Code T (Ioi 0) (fun x : ℝ => x^r) :=
  (logarithm.mul (const r)).exp.congr isOpen_Ioi fun _ hx => (Real.rpow_def_of_pos hx r).symm

end Hilbert16.Interior.Bridge.Code

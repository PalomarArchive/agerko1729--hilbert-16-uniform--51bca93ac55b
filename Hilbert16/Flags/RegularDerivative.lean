module

public import Hilbert16.Flags.RegularOrder

@[expose] public section

/-!
# Differentiating regular expressions in independent coordinates

An escaping free scale itself need not have a convergent expansion.
Its directional derivatives are constant. The closure argument
uses only the derivatives of the logarithmic scales.
-/

noncomputable section
open Function Set Filter Metric Topology
namespace Hilbert16.Elimination.Scales
open Flags Flags.Generated
variable {B : Box} {n : ℕ} {D : Scales B n} {f g : B.Scalar}

def diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (v q : E) := fderiv ℝ f q v

theorem analytic_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {q : E} (h : AnalyticAt ℝ f q) (v : E) :
    AnalyticAt ℝ (diff f v) q :=
  ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp h.fderiv

structure Derivatives (D : Scales B n) (f : B.Scalar) : Prop where
  analytic : ∀ᶠ q in B.nearby, AnalyticAt ℝ f q
  regular : ∀ v, D.Regular (diff f v)

namespace Derivatives

theorem congr (hf : D.Derivatives f) (he : f =ᶠ[B.nearby] g) : D.Derivatives g := by
  have he' : ∀ᶠ q in B.ranges, f =ᶠ[𝓝 q] g := eventually_bind.mp he
  constructor
  · apply eventually_bind.mpr
    filter_upwards [hf.analytic.filter_mono B.ranges_le_nearby,he'] with q hq ha
    exact (hq.congr ha).eventually_analyticAt
  intro v
  refine (hf.regular v).congr (eventually_bind.mpr ?_)
  filter_upwards [he'] with q hq
  exact (hq.fderiv (𝕜 := ℝ)).mono (fun t ht => congrArg (fun d => d v) ht)

theorem affine (D : Scales B n) (L : B.X × B.Y →L[ℝ] ℝ) (c : ℝ) :
    D.Derivatives (fun q => L q + c) where
  analytic := .of_forall fun q => (L.analyticAt q).add analyticAt_const
  regular v := (D.regular_const (L v)).congr (.of_forall fun q => by
    simp [diff])

theorem smul (hf : D.Derivatives f) (c : ℝ) : D.Derivatives (c • f) where
  analytic := hf.analytic.mono fun _ ha => ha.const_smul
  regular v := ((hf.regular v).smul c).congr (hf.analytic.mono fun _ ha => by
    simp only [Pi.smul_apply,diff,fderiv_const_smul ha.differentiableAt,smul_apply])

theorem add (hf : D.Derivatives f) (hg : D.Derivatives g) : D.Derivatives (f+g) where
  analytic := (hf.analytic.and hg.analytic).mono fun _ h => h.1.add h.2
  regular v := ((hf.regular v).add (hg.regular v)).congr ((hf.analytic.and hg.analytic).mono fun _ h => by
    simp only [Pi.add_apply,diff,fderiv_add h.1.differentiableAt h.2.differentiableAt,add_apply])

theorem sum {I : Type*} {F : I → B.Scalar} (s : Finset I)
    (h : ∀ i ∈ s, D.Derivatives (F i)) : D.Derivatives (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hh := affine D 0 0
    simpa only [zero_apply,add_zero,Finset.sum_empty,Pi.zero_def] using hh
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem mul (hf : D.Derivatives f) (hg : D.Derivatives g)
    (hr : D.Regular f) (hs : D.Regular g) : D.Derivatives (f*g) where
  analytic := (hf.analytic.and hg.analytic).mono fun _ h => h.1.mul h.2
  regular v := ((hr.mul (hg.regular v)).add (hs.mul (hf.regular v))).congr
    ((hf.analytic.and hg.analytic).mono fun _ h => by
      simp only [Pi.add_apply,Pi.mul_apply,diff,fderiv_mul h.1.differentiableAt h.2.differentiableAt,
        add_apply,smul_apply,smul_eq_mul])

theorem exp (hf : D.Derivatives f) (hr : D.Regular (Real.exp ∘ f)) :
    D.Derivatives (Real.exp ∘ f) where
  analytic := hf.analytic.mono fun _ h => h.rexp
  regular v := (hr.mul (hf.regular v)).congr (hf.analytic.mono fun _ h => by
    simp only [comp_def,Pi.mul_apply,diff,fderiv_exp h.differentiableAt,smul_apply,smul_eq_mul])

end Derivatives

def Differential (D : Scales B n) := ∀ i, D.Derivatives (D.Z i)

theorem Differential.analytic (hD : D.Differential) : D.Analytic :=
  eventually_all.mpr fun i => (hD i).analytic.filter_mono B.ranges_le_nearby

theorem Differential.monomial (hD : D.Differential) (a : Exponent n) :
    D.Derivatives (D.monomial a) := by
  have hh : D.Derivatives (D.charge a) :=
    Derivatives.sum _ fun i _ => (hD i).smul _
  have hm : D.Derivatives (-D.charge a) := by simpa using hh.smul (-1)
  exact hm.exp (D.regular_monomial a)

theorem Differential.comp {I : Type} [Fintype I] (hD : D.Differential) {s : I → Exponent n}
    (hs : ∀ i, 0 < s i) {F : Space B.Y I ℝ → ℝ} (hf : AnalyticAt ℝ F (B.b,0)) :
    D.Derivatives (F ∘ D.args s) := by
  classical
  refine ⟨(D.regular_comp hs hf).analytic hD.analytic,fun v => ?_⟩
  let a := fun i => diff (D.monomial (s i)) v
  let b := fun i => diff F (basisTerm i) ∘ D.args s
  have ha (i) : D.Regular (a i) := (hD.monomial _).regular _
  have hb (i) : D.Regular (b i) := D.regular_comp hs (analytic_diff hf _)
  refine ((D.regular_comp hs (analytic_diff hf (v.2,0))).add
    (Regular.sum Finset.univ fun i _ => (ha i).mul (hb i))).congr ?_
  have hh := (D.args_limit hD.analytic hs).eventually hf.eventually_analyticAt
  filter_upwards [hh,eventually_all.mpr fun i => (hD.monomial (s i)).analytic] with q hq hm
  have hu := hasFDerivAt_pi.mpr (fun i => (hm i).differentiableAt.hasFDerivAt)
  have hc := hq.differentiableAt.hasFDerivAt.comp q (hasFDerivAt_snd.prodMk hu)
  dsimp only [diff]
  rw [hc.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply]
  change _ = fderiv ℝ F (D.args s q) (v.2,fun i => a i q)
  have he : (v.2,fun i => a i q) = (v.2,0) + ∑ i, a i q • basisTerm i := by
    rw [sum_basis]
    simp
  rw [he,map_add,map_sum]
  simp only [Pi.add_apply,Pi.mul_apply,Finset.sum_apply,map_smul,smul_eq_mul,b,comp_apply,diff]

theorem Regular.derivatives (hf : D.Regular f) (hD : D.Differential) : D.Derivatives f := by
  obtain ⟨P,I,hP,hI,A,F,hF,hf⟩ := hf
  apply Derivatives.congr _ hf
  rw [generated_eq_sum]
  exact Derivatives.sum _ fun p _ => (hD.monomial _).mul (hD.comp A.pos (hF p))
    (D.regular_monomial _) (D.regular_comp A.pos (hF p))

end Hilbert16.Elimination.Scales

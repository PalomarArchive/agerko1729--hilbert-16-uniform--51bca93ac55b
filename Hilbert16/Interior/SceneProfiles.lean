module

public import Hilbert16.Interior.SceneLog
public import Hilbert16.Interior.Resonance

@[expose] public section

/-!
# From scalar preparation to real exponential profiles

The zero-weight inputs become ordinary parameters. Each
nonconstant complex input contributes two signed real
amplitudes of the same nonzero rational weight.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base Diagonal

variable {α ι : Type} [Fintype ι] {U : Generic α} (C : Clock U)

structure Profiles (ι : Type) [Fintype ι] where
  term : ι → Term α
  point : ι → ℂ
  limit : ∀ i, Tendsto (C.value (term i)) U.line (𝓝 (point i))
  vanish : ∀ i, (term i).weight ≠ 0 → point i = 0

namespace Profiles
variable {C} (D : Profiles C ι)

def coeff (p : α) (i : ι) := (D.term i).coefficient p (C.center p)
def fixed (p : α) (i : ι) := if (D.term i).weight = 0 then D.coeff p i else 0
def moving (p : α) (i : ι) := if (D.term i).weight = 0 then 0 else D.coeff p i
def weight (i : ι) := if (D.term i).weight = 0 then 1 else (D.term i).weight

def flow (p : α) (s : ℝ) (i : ι) := D.moving p i * ↑(Real.exp ((D.weight i:ℝ)*s))

theorem weight_ne (i) : D.weight i ≠ 0 := by unfold weight; split <;> simp_all

theorem recover : ∀ᶠ x in U.tested, ∀ i,
    D.fixed x.1 i + D.flow x.1 (C.log x) i = C.value (D.term i) (project x) := by
  filter_upwards [U.from_base.eventually C.positive] with x h i
  change 0 < C.τ (project x) at h
  change _ = D.coeff x.1 i * ↑(C.τ (project x)^((D.term i).weight:ℝ))
  by_cases hw : (D.term i).weight = 0
  · simp [fixed,flow,moving,hw]
  simp [fixed,flow,moving,hw,Clock.log,weight,Real.rpow_def_of_pos h,mul_comm]

theorem fixed_limit : Tendsto (fun x : Point α => D.fixed x.1) U.tested (𝓝 D.point) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  by_cases h : (D.term i).weight = 0
  · refine ((C.expr _).lim (D.limit i)).congr' (.of_forall fun x => ?_)
    simp [Clock.value,Term.eval,h,project,fixed,coeff]
  simp only [fixed,ite_eq_right h,D.vanish i h]
  exact tendsto_const_nhds

theorem flow_limit : Tendsto (fun x : Point α => D.flow x.1 (C.log x)) U.tested (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have h := ((C.expr _).lim (D.limit i)).sub (tendsto_pi_nhds.mp D.fixed_limit i)
  rw [sub_self] at h
  refine h.congr' (D.recover.mono fun x hx => ?_)
  simp only [Function.comp_apply,← hx i,add_sub_cancel_left]

abbrev count (ι : Type) [Fintype ι] := Fintype.card (ι × Bool)
def index (ι : Type) [Fintype ι] := Fintype.equivFin (ι × Bool)

def split (x : ι → ℂ) (i : Fin (count ι)) :=
  let j := (index ι).symm i
  if j.2 then (x j.1).re else (x j.1).im

def join (x : Space (ι → ℂ) (count ι)) (i : ι) :=
  x.1 i + ↑(x.2 (index ι (i,true))) + ↑(x.2 (index ι (i,false)))*Complex.I

theorem join_split (x y : ι → ℂ) : join (x,split y) = x+y := by
  funext i
  simp [join,split,add_assoc]

theorem split_zero : split (0:ι → ℂ) = 0 := by ext; simp [split]
theorem join_zero (x : ι → ℂ) : join (x,0) = x := by ext; simp [join]

theorem continuous_split : Continuous (@split ι _) := by
  refine continuous_pi fun i => ?_
  simp only [split]
  split <;> fun_prop

theorem analytic_join (x : Space (ι → ℂ) (count ι)) : AnalyticAt ℝ join x := by
  refine AnalyticAt.pi fun i => ?_
  have ha : AnalyticAt ℝ (fun w : Space (ι → ℂ) (count ι) => w.1 i) x :=
    ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).analyticAt _).comp analyticAt_fst
  have hb (j) : AnalyticAt ℝ (fun w : Space (ι → ℂ) (count ι) => (w.2 j:ℂ)) x :=
    (Complex.ofRealCLM.analyticAt _).comp
      (((ContinuousLinearMap.proj j : (Fin (count ι) → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd)
  exact (ha.add (hb _)).add ((hb _).mul analyticAt_const)

def exponents (j : Fin (count ι)) := D.weight ((index ι).symm j).1

def initial (p : α) := (D.fixed p,split (D.moving p))
def current (x : Point α) := monomials D.exponents (D.initial x.1) (C.log x)

theorem real_flow (x : Point α) : D.current x = (D.fixed x.1,split (D.flow x.1 (C.log x))) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [current,monomials,initial,exponents,split,flow,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,sub_zero,zero_add,ite_mul]

theorem current_limit : Tendsto D.current U.tested (𝓝 (D.point,0)) := by
  have h := D.fixed_limit.prodMk_nhds (continuous_split.continuousAt.tendsto.comp D.flow_limit)
  rw [split_zero] at h
  exact h.congr' (.of_forall fun x => (D.real_flow x).symm)

theorem current_join : ∀ᶠ x in U.tested, ∀ i, join (D.current x) i = C.value (D.term i) (project x) := by
  filter_upwards [D.recover] with x h i
  rw [real_flow,join_split]
  exact h i

end Profiles
end Hilbert16.Interior.Scene

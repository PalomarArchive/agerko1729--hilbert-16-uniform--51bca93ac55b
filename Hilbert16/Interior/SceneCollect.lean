module

public import Hilbert16.Interior.SceneSheet

@[expose] public section

/-! # Regrouping profiles after subtracting an affine function of log time -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Collect
open Diagonal

variable {Q : Type} {n : ℕ} (r β : Fin n → ℚ) (s : ℚ) (a : Space Q n)

def rate (i) := r i + s*β i

def exponents (i) := if rate r β s i = 0 then 1 else rate r β s i
theorem nonzero (i) : exponents r β s i ≠ 0 := by unfold exponents; split <;> simp_all

def extract (x : Space Q n) : Space (Space Q n) n :=
  ((x.1,fun i => if rate r β s i = 0 then x.2 i else 0),fun i => if rate r β s i = 0 then 0 else x.2 i)

def slide (β : Fin n → ℚ) (x : Space Q n) (v : ℝ) := monomials β x v

def initial (h : ℝ) := extract r β s (slide β a h)

def recover (β : Fin n → ℚ) (w : Space (Space Q n) n × ℝ) : Space Q n :=
  slide β (w.1.1.1,w.1.1.2+w.1.2) w.2

theorem gather (h t v : ℝ) (z : ℝ) (hz : z = v-(s:ℝ)*t-h) :
    monomials (exponents r β s) (initial r β s a h) t =
      extract r β s (slide β (joint r β a t v) (-z)) := by
  have he (i) : (slide β (joint r β a t v) (-z)).2 i =
      (slide β a h).2 i * Real.exp ((rate r β s i:ℝ)*t) := by
    simp only [slide,joint,monomials,rate,hz,Rat.cast_add,Rat.cast_mul,mul_assoc,← Real.exp_add]
    congr 2; ring
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_)
  · change (if rate r β s i = 0 then (slide β a h).2 i else 0) =
      if rate r β s i = 0 then (slide β (joint r β a t v) (-z)).2 i else 0
    rw [he]
    split <;> simp_all
  change (if rate r β s i = 0 then 0 else (slide β a h).2 i)*Real.exp ((exponents r β s i:ℝ)*t) =
    if rate r β s i = 0 then 0 else (slide β (joint r β a t v) (-z)).2 i
  rw [he]
  by_cases h : rate r β s i = 0 <;> simp [exponents,h]

theorem recover_slide (x : Space Q n) (u : ℝ) :
    recover β (extract r β s (slide β x (-u)),u) = x := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : rate r β s i = 0 <;>
    simp [recover,extract,slide,monomials,hi,mul_assoc,← Real.exp_add]

theorem anchor (p : Q) (v : ℝ) : recover β (((p,0),0),v) = (p,0) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp [recover,slide,monomials]

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem analytic_slide (w : Space Q n × ℝ) : AnalyticAt ℝ (fun y : Space Q n × ℝ => slide β y.1 y.2) w := by
  refine (analyticAt_fst.comp analyticAt_fst).prod (AnalyticAt.pi fun i => ?_)
  let h := (ContinuousLinearMap.proj i : Amplitudes n →L[ℝ] ℝ)
  exact ((h.analyticAt _).comp (analyticAt_snd.comp analyticAt_fst)).mul
    (analyticAt_const.mul analyticAt_snd).rexp'

theorem analytic_recover (w : Space (Space Q n) n × ℝ) : AnalyticAt ℝ (recover β) w := by
  let v := fun u : Space (Space Q n) n × ℝ => ((u.1.1.1,u.1.1.2+u.1.2),u.2)
  have h : AnalyticAt ℝ v w := ((analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).prod
    ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)).add (analyticAt_snd.comp analyticAt_fst))).prod analyticAt_snd
  exact (analytic_slide β _).comp h

theorem analytic_extract (w : Space Q n) : AnalyticAt ℝ (extract r β s) w := by
  have h (i) : AnalyticAt ℝ (fun u : Space Q n => u.2 i) w :=
    ((ContinuousLinearMap.proj i : Amplitudes n →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
  unfold extract
  refine (analyticAt_fst.prod (AnalyticAt.pi fun i => ?_)).prod (AnalyticAt.pi fun i => ?_)
  all_goals split <;> first | exact h _ | exact analyticAt_const

theorem limit {X : Type} {F : Filter X} {f : X → Space Q n} {z : X → ℝ} {p : Q} {v : ℝ}
    (hf : Tendsto f F (𝓝 (p,0))) (hz : Tendsto z F (𝓝 v)) :
    Tendsto (fun x => extract r β s (slide β (f x) (-z x))) F (𝓝 ((p,0),0)) := by
  have h := (analytic_slide β _).continuousAt.tendsto.comp (hf.prodMk_nhds hz.neg)
  have h₀ : slide β (p,0) (-v) = (p,0) := Prod.ext rfl (funext fun i => by simp [slide,monomials])
  have h₁ : extract r β s (p,0) = ((p,0),0) := by simp [extract]; rfl
  rw [h₀] at h
  rw [← h₁]
  exact (analytic_extract r β s _).continuousAt.tendsto.comp h

end Hilbert16.Interior.Scene.Collect


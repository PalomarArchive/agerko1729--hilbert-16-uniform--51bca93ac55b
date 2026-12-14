module

public import Hilbert16.Interior.PoleRay

@[expose] public section

/-! # Analytic and algebraic data of every moving-center equation -/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Poles
open Base Scalar

inductive Signal (m : ℕ)
  | center (r : Ray m)
  | velocity (r : Ray m)
  | leading (i : Fin (m+1))
  | pole (r : Ray m) (i : Fin (m+1))
  | num (r : Ray m) (i : Fin (m+1))
  | den (r : Ray m) (i : Fin (m+1))
  deriving Fintype

variable {m : ℕ}

def records (a q b v : Coeff m) : Signal m → ℂ
  | .center r => r.center b
  | .velocity r => r.center v
  | .leading i => a i
  | .pole r i => r.poleAt b i
  | .num r i => r.cleared a q b v i
  | .den r i => r.translated a b i

theorem records_mem {α X : Type} {F : Setting α X} {a q b v : X → Coeff m}
    (ha : ∀ i, (fun x => a x i) ∈ ring F) (hq : ∀ i, (fun x => q x i) ∈ ring F)
    (hb : ∀ i, (fun x => b x i) ∈ ring F) (hv : ∀ i, (fun x => v x i) ∈ ring F)
    (i : Signal m) : (fun x => records (a x) (q x) (b x) (v x) i) ∈ ring F := by
  have hc (r : Ray m) (z : X → Coeff m) (hz : ∀ i, (fun x => z x i) ∈ ring F) :
      (fun x => (r.center (z x):ℂ)) ∈ ring F := by
    unfold Ray.center
    cases r.pole with
    | none => exact parameter_mem F (fun _ => 0)
    | some j => exact real_mem (hz j)
  have hs (r : Ray m) : (fun _ => (r.sign:ℂ)) ∈ ring F := parameter_mem F (fun _ => r.sign)
  have ht (r : Ray m) (z : X → Coeff m) (hz : ∀ i, (fun x => z x i) ∈ ring F)
      (i : Fin (m+1)) : (fun x => r.translated (z x) (b x) i) ∈ ring F :=
    (ring F).mul_mem (shift_mem hz (hc r b hb) i) ((ring F).pow_mem (hs r) i.val)
  cases i with
  | center r => exact hc r b hb
  | velocity r => exact hc r v hv
  | leading i => exact ha i
  | pole r i => exact (ring F).mul_mem (hs r) ((ring F).sub_mem (hb i) (hc r b hb))
  | den r i => exact ht r a ha i
  | num r i =>
    exact (ring F).mul_mem (hs r) ((ring F).sub_mem (ht r q hq i) ((ring F).mul_mem (hc r v hv) (ht r a ha i)))

theorem records_at {a q b v : ℝ → Coeff m} {x : ℝ} (ha : AnalyticAt ℝ a x)
    (hq : AnalyticAt ℝ q x) (hb : AnalyticAt ℝ b x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun t => records (a t) (q t) (b t) (v t)) x := by
  have hc (r : Ray m) (z : ℝ → Coeff m) (hz : AnalyticAt ℝ z x) :
      AnalyticAt ℝ (fun t => (r.center (z t):ℂ)) x := by
    unfold Ray.center
    cases r.pole with
    | none => change AnalyticAt ℝ (fun _ : ℝ => (0:ℂ)) x; exact analyticAt_const
    | some j =>
      exact (Complex.ofRealCLM.analyticAt _).comp ((Complex.reCLM.analyticAt _).comp (analytic_project hz j))
  have ht (r : Ray m) (z : ℝ → Coeff m) (hz : AnalyticAt ℝ z x) (i : Fin (m+1)) :
      AnalyticAt ℝ (fun t => r.translated (z t) (b t) i) x :=
    (analytic_shift hz (hc r b hb) i).mul analyticAt_const
  refine AnalyticAt.pi fun i => ?_
  cases i with
  | center r => exact hc r b hb
  | velocity r => exact hc r v hv
  | leading i => exact analytic_project ha i
  | pole r i => exact analyticAt_const.mul ((analytic_project hb i).sub (hc r b hb))
  | den r i => exact ht r a ha i
  | num r i => exact analyticAt_const.mul ((ht r q hq i).sub ((hc r v hv).mul (ht r a ha i)))

def data (p : Connector.Data m) (x : ℝ) (w : Signal m → ℂ) :=
  ∃ b v, (∃ k, ListAt (specialize p.1 x) b k) ∧
    (∀ i, Slope (specialize p.1 x) (partialX p.1 x) (b i) (v i)) ∧
    w = records (specialize p.1 x) (specialize p.2 x) b v

theorem algebraic_data (m : ℕ) : AlgebraicData (data (m := m)) := by
  classical
  intro X F w hw
  let a := fun x => specialize (F.parameter x).1 (F.variableAt x)
  let d := fun x => partialX (F.parameter x).1 (F.variableAt x)
  let q := fun x => specialize (F.parameter x).2 (F.variableAt x)
  have H (x : X) : ∃ (b v : Coeff m), data (F.parameter x) (F.variableAt x) (w x) →
      (∃ k, ListAt (a x) b k) ∧ (∀ i, Slope (a x) (d x) (b i) (v i)) ∧ w x = records (a x) (q x) b v := by
    by_cases h : data (F.parameter x) (F.variableAt x) (w x)
    · obtain ⟨b,v,h⟩ := h
      exact ⟨b,v,fun _ => h⟩
    exact ⟨0,0,fun he => (h he).elim⟩
  choose b v hh using H
  have he := hw.mono fun x hx => hh x hx
  have ha := specialize_mem F Prod.fst
  have hd := partial_mem F Prod.fst
  have hq := specialize_mem F Prod.snd
  have hb := roots ha (he.mono fun _ h => h.1)
  have hv := fun i => slope_mem ha hd (hb i) (he.mono fun _ h => h.2.1 i)
  exact fun i => congr_mem (records_mem ha hq hb hv i) (he.mono fun _ h => (congrFun h.2.2 i).symm)

end Hilbert16.Interior.Poles

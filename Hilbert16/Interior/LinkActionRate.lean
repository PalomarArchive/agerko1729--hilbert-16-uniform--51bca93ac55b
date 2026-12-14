module

public import Hilbert16.Interior.LinkActionAnnulus

@[expose] public section

/-! # Differential factors in straight action and on subintervals -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive

variable {y : Plane} (h : Region y) {u d t : ℝ}
namespace Region
include h

theorem restrictG (up : Bool) (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (ht : t ∈ Time) :
    rateG up (cut y (base up u d) d) t = d * rateG up y (u+d*t) := by
  have he := (Real.exp_ne_zero (turn y (base up u d)))
  change stretch y _ ≠ 0 at he
  rw [rateG,h.rate_cut (base_pos _ hu hv) hd (side_time _ ht).1,rateG,base_side]
  have hh (a b c : ℝ) (h : b ≠ 0) : (a/b)/(c/b) = a/c := by
    by_cases hc : c = 0
    · simp [hc]
    field_simp
  cases up <;> simp only [Additive.slope,cut,Bool.false_eq_true,↓reduceIte,← neg_div,
    hh _ _ _ he] <;> ring

theorem restrictH (hu : 0 ≤ u) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    rateH (cut y u d) t = rateH y (u+d*t) := by
  rw [rateH,h.stretch_cut hu hd ht,h.rate_cut hu hd ht,rateH]
  have h₀ := (h.positive (add_nonneg hu (mul_nonneg hd ht))).ne'
  have h₁ : stretch y u ≠ 0 := Real.exp_ne_zero _
  field_simp

end Region

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : X} {s : X → ℝ} {v : X → Plane}

theorem analyticG (up : Bool) (hy : AnalyticAt ℝ v p) (hr : Region (v p)) (hs : AnalyticAt ℝ s p)
    (ht : s p ∈ Time) : AnalyticAt ℝ (fun x => rateG up (v x) (s x)) p := by
  have ha : AnalyticAt ℝ (fun x => Additive.slope up (v x).1) p := by
    cases up
    · exact (analyticAt_fst.comp hy).neg
    exact analyticAt_fst.comp hy
  exact ha.div ((analytic_turn up hy hr hs ht).rexp'.add (analyticAt_snd.comp hy)) (hr.positive (side_time _ ht).1).ne'

theorem analyticH (hy : AnalyticAt ℝ v p) (hr : Region (v p)) (hs : AnalyticAt ℝ s p)
    (ht : s p ∈ Time) : AnalyticAt ℝ (fun x => rateH (v x) (s x)) p := by
  have ha := (analytic_turn true hy hr hs ht).rexp'
  exact ha.div (ha.add (analyticAt_snd.comp hy)) (hr.positive ht.1).ne'

end Hilbert16.Interior.Links.Action


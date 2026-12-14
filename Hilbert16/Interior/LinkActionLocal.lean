module

public import Hilbert16.Interior.LinkActionLayers

@[expose] public section

/-! # Analytic profiles anchored to the new ends at each stage -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive

def start (e : Bool) : ℝ := if e then 0 else 1
def travelled (up : Bool) (y : Plane) (t : ℝ) := turn y (side up t)
def monomial (up e : Bool) (b : ℝ) (y : Plane) (t : ℝ) :=
  Real.exp (b*(travelled up y t-travelled up y (start e)))

theorem start_mem (e : Bool) : start e ∈ Time := by cases e <;> simp [start,Time]

variable {n : ℕ} (E : Profile n) (up : Bool) (β : Amplitudes n)

def scale (a : Amplitudes n) (y : Plane) (t : ℝ) (i : Fin n) := a i*monomial up (E.endAt i) (β i) y t
def transmit (a : Amplitudes n) (y : Plane) (u d : ℝ) (i : Fin n) :=
  values E up β a y (u+d*start (E.endAt i)) i

theorem scale_zero (y : Plane) (t : ℝ) : scale E up β 0 y t = 0 := by ext; simp [scale]

theorem restrict_profiles (a : Amplitudes n) {y : Plane} (hy : Region y) {u d t : ℝ}
    (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (ht : t ∈ Time) :
    scale E up β (transmit E up β a y u d) (cut y (base up u d) d) t =
      values E up β a y (u+d*t) := by
  have he (s : ℝ) (hs : s ∈ Time) : travelled up (cut y (base up u d) d) s =
      turn y (side up (u+d*s))-turn y (base up u d) := by
    rw [travelled,hy.turn_cut (base_pos _ hu hv) hd (side_time up hs).1,base_side]
  funext i
  simp only [scale,transmit,values,power,monomial,he t ht,he _ (start_mem _),mul_assoc,← Real.exp_add]
  congr 2
  ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : X} {s : X → ℝ} {a : X → Amplitudes n} {y : X → Plane}

theorem analytic_side (hs : AnalyticAt ℝ s p) : AnalyticAt ℝ (fun x => side up (s x)) p := by
  cases up
  · exact analyticAt_const.sub hs
  exact hs

theorem analytic_turn (hy : AnalyticAt ℝ y p) (hr : Region (y p)) (hs : AnalyticAt ℝ s p)
    (ht : s p ∈ Time) : AnalyticAt ℝ (fun x => travelled up (y x) (s x)) p :=
  (hr.analytic (side_time _ ht).1).comp_of_eq (hy.prod (analytic_side up hs)) rfl

theorem analytic_values (hy : AnalyticAt ℝ y p) (hr : Region (y p)) (ha : AnalyticAt ℝ a p)
    (hs : AnalyticAt ℝ s p) (ht : s p ∈ Time) :
    AnalyticAt ℝ (fun x => values E up β (a x) (y x) (s x)) p := by
  have h (e : Bool) : AnalyticAt ℝ (fun x => height (y x) e) p := by
    cases e
    · exact (analyticAt_log (add_pos_of_pos_of_nonneg zero_lt_one hr.sign)).comp_of_eq
        (analyticAt_const.add (analyticAt_fst.comp hy)) rfl
    exact analyticAt_const
  exact AnalyticAt.pi fun i => (analyticAt_pi_iff.mp ha i).mul
    (analyticAt_const.mul ((analytic_turn up hy hr hs ht).sub (h _))).rexp'

theorem analytic_scale (hy : AnalyticAt ℝ y p) (hr : Region (y p)) (ha : AnalyticAt ℝ a p)
    (hs : AnalyticAt ℝ s p) (ht : s p ∈ Time) :
    AnalyticAt ℝ (fun x => scale E up β (a x) (y x) (s x)) p :=
  AnalyticAt.pi fun i => (analyticAt_pi_iff.mp ha i).mul
    (analyticAt_const.mul ((analytic_turn up hy hr hs ht).sub
      (analytic_turn up hy hr analyticAt_const (start_mem _)))).rexp'

end Hilbert16.Interior.Links.Action


module

public import Hilbert16.Interior.LargeRoot

@[expose] public section

/-! # The additive endpoint graph from a pair of physical logarithmic actions -/

namespace Hilbert16.Interior.Additive

open Dulac Filter Set Function
open scoped Topology

noncomputable section

variable (up : Bool)

def action (t : ℝ) := Real.exp (slope up t)
def q (t : Plane) := action up (peak up t)
def length (t : Plane) := t.2-t.1

def data (w : ℝ × Plane) : Params :=
  let k := q up w.2
  let L := length w.2
  (k,k*Real.exp L+w.1*L,w.1/k)

theorem q_pos (t : Plane) : 0 < q up t := Real.exp_pos _

theorem q_factor (t : Plane) (s : ℝ) :
    q up t * Real.exp (length t * side up s) = action up (t.1 + length t*s) := by
  simp only [q,action,← Real.exp_add]
  congr 1
  cases up <;> simp [slope,peak,side,length]
  ring

theorem analytic_action (t : ℝ) : AnalyticAt ℝ (action up) t := by
  cases up
  · exact analyticAt_id.neg.rexp'
  exact analyticAt_id.rexp'

theorem analytic_data (w : ℝ × Plane) : AnalyticAt ℝ (data up) w := by
  have hq : AnalyticAt ℝ (fun u : ℝ × Plane => q up u.2) w :=
    ((analytic_action _ _).comp (analytic_peak _ _)).comp analyticAt_snd
  have hL : AnalyticAt ℝ (fun u : ℝ × Plane => length u.2) w :=
    (analyticAt_snd.comp analyticAt_snd).sub (analyticAt_fst.comp analyticAt_snd)
  exact hq.prod (((hq.mul hL.rexp').add (analyticAt_fst.mul hL)).prod
    (analyticAt_fst.div hq (q_pos up _).ne'))

def Valid (w : ℝ × Plane) := 0 < length w.2 ∧ |w.1/q up w.2| < 1/2

variable {up} {w : ℝ × Plane}

theorem Valid.equation (_h : Valid up w) :
    advance (delta (data up w)) (length w.2) = corrected (data up w) / lower (data up w) := by
  have hv := (q_pos up w.2).ne'
  unfold advance delta corrected lower data
  dsimp only
  field_simp

theorem Valid.lower_lt (h : Valid up w) : lower (data up w) < corrected (data up w) := by
  have hd : -(1/2:ℝ) < delta (data up w) := (abs_lt.mp h.2).1
  have he := advance_mono hd zero_mem (lt_trans zero_mem h.1) h.1
  rw [h.equation] at he
  exact (one_lt_div (show 0 < lower (data up w) from q_pos _ _)).mp (by simpa [advance] using he)

theorem Valid.corner (h : Valid up w) : Corner (data up w) :=
  ⟨q_pos _ _,h.lower_lt.le,h.2⟩

theorem Valid.span_eq (h : Valid up w) : span (data up w) = length w.2 :=
  agrees (abs_lt.mp h.2).1 (lt_trans zero_mem h.1) h.equation

theorem Valid.point_eq (h : Valid up w) (s : ℝ) :
    point up (data up w) s = action up (w.2.1+length w.2*s) := by
  rw [point,h.span_eq]
  exact q_factor ..

theorem delta_eq (up : Bool) (w : ℝ × Plane) : delta (data up w) * lower (data up w) = w.1 :=
  div_mul_cancel₀ _ (q_pos _ _).ne'

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}

def inputBox (D : Domain Q) (a b q d : ℝ) : Domain (Input Q n × ℝ) :=
  let D₁ := D.pull (fun p : Input Q n × ℝ => p.1.1) (fun _ => analyticAt_fst.comp analyticAt_fst)
  let D₂ := (ampBox a).pull (fun p : Input Q n × ℝ => p.1.2.1)
    (fun _ => analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst))
  let D₃ := (domain q d).pull (fun p : Input Q n × ℝ => p.1.2.2)
    (fun _ => analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
  window (both D₁ (both D₂ D₃)) Prod.snd (fun _ => analyticAt_snd) b

theorem mem_inputBox (D : Domain Q) {a b q d : ℝ} (ha : 0 < a) (hb : 0 < b) (v : Input Q n × ℝ) :
    v ∈ (inputBox D a b q d).U ↔
      v.1.1 ∈ D.U ∧ ‖v.1.2.1‖ < a ∧ v.1.2.2 ∈ (domain q d).U ∧ |v.2| < b := by
  unfold inputBox
  simp only [mem_window _ _ _ hb.le,mem_both,Domain.pull,mem_preimage,mem_ampBox ha,and_assoc]

end
end Hilbert16.Interior.Additive

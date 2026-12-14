module

public import Hilbert16.Interior.Damping

@[expose] public section

/-!
# The matching equations of the two damped root rules

The admissible domain J for length and gain may impose
additional strict margins for the separate regimes.
The real domain estimate works on the whole nonnegative
quadrant, including at bounded corners.
-/

namespace Hilbert16.Interior.Damped

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

variable {P Q Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}

variable (B : Damped Q n) (E : Domain Q) (K : Set Q) (ρ R : ℝ)

structure Kit where
  regular : B.Regular K ρ R
  subset : E.U ⊆ K
  cap : ℝ
  pos : 0 < cap
  small : cap ≤ ρ
  solves : Model.corner K cap ⊆ valid B.model.field

variable {K ρ R}

theorem kit [CompleteSpace Q] (hK : IsCompact K) (hE : E.U ⊆ K)
    (hρ : 0 < ρ) (hR : 0 < R) (he : B.Regular K ρ R) : Nonempty (B.Kit E K ρ R) := by
  obtain ⟨δ,hδ,h₁,ht⟩ := B.model.box hK hρ hR (B.regular he)
  exact ⟨⟨he,hE,δ,hδ,h₁,fun _ h => (ht _ h).1⟩⟩

variable {B E} (A : B.Kit E K ρ R) (J : Domain Plane)
  (D : Frame P) (g : P →L[ℝ] Box.Params Q n)

def Kit.domain : Domain (Independent Q n × ℝ) :=
  both ((Model.domain E A.cap).pull (fun w => (B.encode w.1,w.2))
    (fun _ => ((B.analytic_encode _).comp analyticAt_fst).prod analyticAt_snd))
    (J.pull (fun w => w.1.2.2) (fun _ => analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)))

theorem Kit.mem_domain (w : Independent Q n × ℝ) :
    w ∈ (A.domain J).U ↔ (B.encode w.1,w.2) ∈ (Model.domain E A.cap).U ∧ w.1.2.2 ∈ J.U :=
  mem_both _ _ _

def Kit.rule : D.Transfer (Independent Q n) where
  coeff v := B.coeff (g v.1,v.2)
  analytic_coeff _ _ := (B.analytic_coeff _).comp (((g.analyticAt _).comp analyticAt_fst).prod analyticAt_snd)
  F := B.F
  dom := A.domain J
  solves _ h := B.encoded_valid (A.solves (Model.domain_sub E A.subset A.pos ((A.mem_domain J _).mp h).1))

variable {D g} {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}

def Relation (B : Damped Q n) (D : Frame P) (g : P →L[ℝ] Box.Params Q n)
    (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ q ∈ U, fderiv ℝ (D.state p) q (V q) =
    B.velocity (g p) (D.time p q) (D.state p q) * D.speed p V q

theorem Kit.consistent (h : D.Regular p V U) (he : B.Relation D g p V U)
    (hz : ∀ q ∈ U, |D.state p q| ≤ R) : (A.rule J D g).Consistent p V U := by
  intro x y hr ha q hq ht
  let u := D.time p x
  let v := D.time p y
  let t := D.time p q
  let s := D.clock p (x,y) q
  let w := B.coeff (g p,u,v)
  have hL : 0 < v-u := h.positive hr
  have hs : u+(v-u)*s = t := by
    change u+(v-u)*((t-u)/(v-u)) = t
    rw [mul_div_cancel₀ _ hL.ne']
    ring
  have ha' : (B.encode w,D.state p x) ∈ Model.corner K A.cap :=
    Model.domain_sub E A.subset A.pos ((A.mem_domain J _).mp ha).1
  have hi : Model.Input K ρ (B.encode w) := ⟨ha'.1,ha'.2.1.trans A.small,ha'.2.2.1,ha'.2.2.2.1⟩
  refine ⟨?_,B.analytic_at (B.model.analytic_field (B.regular A.regular) hi ⟨ht,abs_le.mp (hz _ hq)⟩)⟩
  change (v-u)*_ = B.F (B.coeff (g p,u,v),s,_) * _
  rw [B.val_field,hs,he q hq,mul_assoc]

theorem Kit.covers (h : D.Regular p V U) (hr : Surface.Runs V U x y)
    (hE : (g p).1 ∈ E.U) (hb : 0 < (g p).2.2)
    (ha : ‖B.toBox.X (g p) (D.time p x)‖ < A.cap) (hc : ‖B.toBox.X (g p) (D.time p y)‖ < A.cap)
    (hz : |D.state p x| < A.cap)
    (hJ : (B.coeff (g p,D.time p x,D.time p y)).2.2 ∈ J.U) :
    D.args (A.rule J D g).coeff (p,x,y) ∈ (A.rule J D g).dom.U := by
  have hL := h.positive hr
  have hb' : 0 < B.toBox.amount (g p) (D.time p x,D.time p y) :=
    mul_pos hb (wave_positive ..)
  refine (A.mem_domain _ _).mpr ⟨(Model.mem_domain _ A.pos _).mpr ?_,hJ⟩
  refine ⟨hE,B.toBox.amplitudes_bound _ _ _ _ ha hc,hL,?_,?_,?_,?_,hz⟩
  · change 0 < (if B.weighted then _ else _)
    cases hw : B.weighted <;> simpa [Kit.rule,Frame.args,Frame.times,coeff,hw,Frame.length] using mul_pos hL hb'
  · change |(1:ℝ)| < 2
    norm_num
  all_goals change |(0:ℝ)| < A.cap; simpa using A.pos

theorem Kit.serves [CompleteSpace Q] (S : Slots (Independent Q n) Z)
    (h : D.Regular p V U) (hr : Surface.Runs V U x y)
    (he : B.Relation D g p V U) (hz : ∀ q ∈ U, |D.state p q| ≤ R)
    (hE : (g p).1 ∈ E.U) (hb : 0 < (g p).2.2)
    (ha : ‖B.toBox.X (g p) (D.time p x)‖ < A.cap) (hc : ‖B.toBox.X (g p) (D.time p y)‖ < A.cap)
    (h₀ : |D.state p x| < A.cap)
    (hJ : (B.coeff (g p,D.time p x,D.time p y)).2.2 ∈ J.U) :
    ∃ z, Nonempty (Physical ((A.rule J D g).graph S).rule p V (x,y) z) := by
  have hh := A.covers J h hr hE hb ha hc h₀ hJ
  exact ⟨_,(A.rule J D g).physical S h (A.consistent J h he hz) hr hh⟩

end
end Hilbert16.Interior.Damped

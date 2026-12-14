module

public import Hilbert16.Interior.Nonvanishing

@[expose] public section

/-! # Common independent margins and analytic graph equations for B and C -/

namespace Hilbert16.Interior

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem corner_mono (K : Set Q) {a b : ℝ} (hab : a ≤ b) :
    Model.corner (n := n) K a ⊆ Model.corner K b := by
  rintro _ ⟨hK,ha,hL,hW,hc,hb,hB,hu⟩
  exact ⟨hK,ha.trans hab,hL,hW,hc,hb.trans hab,hB.trans hab,hu.trans hab⟩

namespace Box

variable (B : Box Q n) (E : Domain Q) (K : Set Q) (ρ R : ℝ)

structure Kit where
  regular : B.regular K ρ R
  subset : E.U ⊆ K
  cap : ℝ
  pos : 0 < cap
  small : cap ≤ ρ
  one : cap ≤ 1
  solves : ∀ a, Model.corner K cap ⊆ valid (B.model a).field
  room : ∀ a, ∀ w ∈ Model.corner K cap, ∀ s ∈ Time, |solution (B.model a).field w s| < R

variable {K ρ R}

theorem kit [CompleteSpace Q] (hK : IsCompact K) (hE : E.U ⊆ K)
    (hρ : 0 < ρ) (hR : 0 < R) (he : B.regular K ρ R) : Nonempty (B.Kit E K ρ R) := by
  have hb (b) := (B.model b).box hK hρ hR (B.model_regular he b)
  obtain ⟨δ,hδ,h₁,ht⟩ := hb true
  obtain ⟨ε,hε,_,hf⟩ := hb false
  let d := min 1 (min δ ε)
  have h₂ : d ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : d ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨he,hE,d,lt_min zero_lt_one (lt_min hδ hε),h₂.trans h₁,min_le_left _ _,?_,?_⟩⟩
  · intro a u hu
    cases a
    · exact (hf _ (corner_mono K h₃ hu)).1
    exact (ht _ (corner_mono K h₂ hu)).1
  intro a u hu
  cases a
  · exact (hf _ (corner_mono K h₃ hu)).2.1
  exact (ht _ (corner_mono K h₂ hu)).2.1

variable {B E} (A : B.Kit E K ρ R) (D : Frame P) (g : P →L[ℝ] Params Q n)

def gap (long : Bool) (L : ℝ) := if long then L-1/2 else 2-L

def Kit.domain (long : Bool) : Domain (Model.Point Q n) :=
  (window (Model.domain E A.cap) (Model.slots 3) (Model.analytic_slots 3) A.cap).restrict
    (fun p => gap long (Model.slots 0 p)) (fun x _ => by
      cases long
      · exact analyticAt_const.sub (Model.analytic_slots 0 x)
      exact (Model.analytic_slots 0 x).sub analyticAt_const)

theorem Kit.mem_domain (long : Bool) (x : Model.Point Q n) :
    x ∈ (A.domain long).U ↔ x ∈ (Model.domain E A.cap).U ∧
      |Model.slots 3 x| < A.cap ∧ 0 < gap long (Model.slots 0 x) := by
  change (x ∈ (window _ _ _ _).U ∧ _) ↔ _
  rw [mem_window _ _ _ A.pos.le,and_assoc]
  rfl

def Kit.rule (long : Bool) : D.Transfer (Args Q n) where
  coeff v := B.coeff long (g v.1,v.2)
  analytic_coeff _ _ := (B.analytic_coeff _ _).comp (((g.analyticAt _).comp analyticAt_fst).prod analyticAt_snd)
  F := (B.model long).field
  dom := A.domain long
  solves _ h := A.solves long (Model.domain_sub E A.subset A.pos h.1.1)

variable {D g} {p : P} {V : Plane → Plane} {U : Set Plane}

def Relation (B : Box Q n) (D : Frame P) (g : P →L[ℝ] Params Q n)
    (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ q ∈ U, fderiv ℝ (D.state p) q (V q) = B.gain (g p) (D.time p q) *
    B.f ((g p).1,B.X (g p) (D.time p q),D.state p q) * D.speed p V q

theorem Kit.consistent (h : D.Regular p V U) (he : B.Relation D g p V U)
    (hz : ∀ q ∈ U, |D.state p q| ≤ R) (long : Bool) :
    (A.rule D g long).Consistent p V U := by
  intro x y hr ha q hq ht
  let u := D.time p x
  let v := D.time p y
  let t := D.time p q
  let s := D.clock p (x,y) q
  let w := B.coeff long (g p,u,v)
  have hL : 0 < v-u := h.positive hr
  have hs : u+(v-u)*s = t := by
    change u+(v-u)*((t-u)/(v-u)) = t
    rw [mul_div_cancel₀ _ hL.ne']
    ring
  have ha' : (w,D.state p x) ∈ Model.corner K A.cap := Model.domain_sub E A.subset A.pos ha.1.1
  have hi : Model.Input K ρ w := ⟨ha'.1,ha'.2.1.trans A.small,ha'.2.2.1,ha'.2.2.2.1⟩
  refine ⟨?_,(B.model long).analytic_field (B.model_regular A.regular _) hi ⟨ht,abs_le.mp (hz _ hq)⟩⟩
  change (v-u)*_ = (B.model long).field (B.coeff long (g p,u,v),s,_) * _
  rw [B.val_field,hs,he q hq]
  dsimp only [t]
  ring

end Box
end
end Hilbert16.Interior

module

public import Hilbert16.Interior.BoxRules
public import Hilbert16.Interior.Anchored

@[expose] public section

/-!
# Endpoint-centred rules for small action and tiny gain (A and F)

An affine state centring or a division by a state at the
chosen endpoint may enter the coefficient assignment.
The physical equation is needed only inside the strip.
The signed peak coefficient may vanish identically.
-/

namespace Hilbert16.Interior.Box

open Dulac Set Filter Function Assembly
open scoped Topology

noncomputable section

variable {Q : Type} {n : ℕ} (B : Box Q n)

def Gains (L b δ : ℝ) : Prop :=
  (L ≤ 1 → L*|b| < δ) ∧ (1 ≤ L → |b| < δ) ∧ (B.weighted = false → L*|b| < δ)

theorem gains_of_charge {L b δ : ℝ} (hL : 0 ≤ L)
    (h : |b| * charge B.r L < Real.exp (-B.r)*δ) : B.Gains L b δ := by
  obtain ⟨h₁,h₂,h₃⟩ := Frame.small_gains (m := 1) (δ := δ) (abs_nonneg b) B.nonneg hL zero_lt_one
    (by simpa using h)
  exact ⟨h₁,h₂,fun he => h₃ (by simp [r,he])⟩

theorem gains_of_tiny {L b δ : ℝ} (hw : B.weighted = true) (h : |b| < δ) : B.Gains L b δ :=
  ⟨fun hL => (mul_le_of_le_one_left (abs_nonneg _) hL).trans_lt h,fun _ => h,by simp [hw]⟩

theorem gains_of_zero {L δ : ℝ} (hd : 0 < δ) : B.Gains L 0 δ := by simp [Gains,hd]

theorem signed_choose {L b δ : ℝ} (hL : 0 ≤ L) (hd : 0 < δ) (h : B.Gains L b δ) :
    ∃ long, |B.weights long L b 1| < δ ∧ |B.weights long L b 2| < δ ∧
      |B.weights long L b 3| < δ ∧ 0 < gap long L := by
  rcases le_total L 1 with hlow | hhigh
  · refine ⟨false,?_⟩
    simp [weights,abs_mul,abs_of_nonneg hL,h.1 hlow,hd,gap]
    linarith
  have he := h.2.1 hhigh
  have hh : 0 < gap true L := by unfold gap; norm_num; linarith
  refine ⟨true,?_⟩
  cases hw : B.weighted
  · simp [weights,hw,abs_mul,abs_of_nonneg hL,h.2.2 hw,hd,he,hh]
  simp [weights,hw,hd,he,hh]

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Label (P Q : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (n : ℕ) where
  B : Box Q n
  O : Domain Q
  K : Set Q
  ρ : ℝ
  R : ℝ
  A : B.Kit O K ρ R
  D : Frame (P × Plane)
  g : P × Plane → Params Q n
  analytic : ∀ z ∈ D.region.U, AnalyticAt ℝ g z.1

namespace Label

variable (L : Label P Q n)

def rule (long : Bool) : L.D.Transfer (Args Q n) where
  coeff v := L.B.coeff long (L.g v.1,v.2)
  analytic_coeff v hv := by
    have hg := L.analytic _ ((L.D.mem_base _ _).mp hv).1
    have hc := L.B.analytic_coeff long (L.g v.1,(L.D.times v).2)
    exact hc.comp_of_eq ((hg.comp_of_eq (analyticAt_fst (p := L.D.times v)) rfl).prod analyticAt_snd) rfl
  F := (L.B.model long).field
  dom := L.A.domain long
  solves _ h := L.A.solves _ (Model.domain_sub L.O L.A.subset L.A.pos h.1.1)

def Relation (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ x ∈ U, L.D.Regular (p,x) V U ∧ ∀ u ∈ U, |L.D.state (p,x) u| ≤ L.R →
    let a := L.g (p,x)
    let t := L.D.time (p,x) u
    fderiv ℝ (L.D.state (p,x)) u (V u) =
      L.B.gain a t * L.B.f (a.1,L.B.X a t,L.D.state (p,x) u) * L.D.speed (p,x) V u

variable {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}

theorem matching (long : Bool) (he : L.Relation p V U) : (L.rule long).Matches p V U := by
  intro x y hr ha
  let D := L.D
  let q := L.g (p,x)
  obtain ⟨h,hh⟩ := he _ hr.start
  let a := D.time (p,x) x
  let b := D.time (p,x) y
  let c := L.B.coeff long (q,a,b)
  have hi : 0 < b-a := h.positive hr
  have ha' : (c,D.state (p,x) x) ∈ Model.corner L.K L.A.cap :=
    Model.domain_sub L.O L.A.subset L.A.pos ha.1.1
  have hc : Model.Input L.K L.ρ c := ⟨ha'.1,ha'.2.1.trans L.A.small,ha'.2.2.1,ha'.2.2.2.1⟩
  refine h.exact_bounded hr (L.A.solves long ha') (L.A.room long _ ha') (fun u hu ht hz => ?_)
  let s := D.clock (p,x) (x,y) u
  have hs : a+(b-a)*s = D.time (p,x) u := by
    change a+(b-a)*((D.time (p,x) u-a)/(b-a)) = _
    rw [mul_div_cancel₀ _ hi.ne']
    ring
  refine ⟨?_,(L.B.model long).analytic_field (L.B.model_regular L.A.regular _) hc ⟨ht,abs_le.mp hz⟩⟩
  change (b-a)*fderiv ℝ (L.D.state (p,x)) u (V u) =
    (L.B.model long).field (L.B.coeff long (q,a,b),s,_) * _
  rw [L.B.val_field,hs,hh _ hu hz]
  dsimp only [D,q]
  ring

def peakGain (p : P) (x y : Plane) :=
  L.B.amount (L.g (p,x)) (L.D.time (p,x) x,L.D.time (p,x) y)

theorem serves [CompleteSpace Q] (S : Slots (Args Q n) Z) (hr : Surface.Runs V U x y)
    (he : L.Relation p V U) (hE : (L.g (p,x)).1 ∈ L.O.U)
    (hc : L.B.Gains (L.D.length (p,x) (x,y)) (L.peakGain p x y) L.A.cap)
    (hx : ‖L.B.X (L.g (p,x)) (L.D.time (p,x) x)‖ < L.A.cap)
    (hy : ‖L.B.X (L.g (p,x)) (L.D.time (p,x) y)‖ < L.A.cap) (hz : |L.D.state (p,x) x| < L.A.cap) :
    ∃ l z, Nonempty (Physical ((L.rule l).graph S).anchored.rule p V (x,y) z) := by
  have h := (he _ hr.start).1
  obtain ⟨l,h₁,h₂,h₃,h₄⟩ := L.B.signed_choose (h.positive hr).le L.A.pos hc
  refine ⟨l,(L.rule l).anchored S hr h (L.matching l he)
    ((L.A.mem_domain _ _).mpr ⟨(Model.mem_domain _ L.A.pos _).mpr ?_,h₃,h₄⟩)⟩
  exact ⟨hE,L.B.amplitudes_bound _ _ _ _ hx hy,h.positive hr,zero_lt_one,
    h₃.trans (L.A.one.trans_lt (by norm_num)),h₁,h₂,hz⟩

end Label
end
end Hilbert16.Interior.Box

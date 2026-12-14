module

public import Hilbert16.Interior.TwoGraphs

@[expose] public section

/-! # Physical realization of the logarithmic annular rules I and J -/

namespace Hilbert16.Interior.TwoClock

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

variable {P Q Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m n : ℕ}

structure Label (P Q : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (m n : ℕ) where
  C : Cone m n
  f : KernelArg (Ordinary Q m) n → ℝ
  O : Domain Q
  K : Set Q
  sub : O.U ⊆ K
  d : ℝ
  ρ : ℝ
  R : ℝ
  G : Envelope f (working K d) ρ R C.envelope
  pos : 0 < d
  D : Frame (P × Plane)
  g : P × Plane → Info Q m n
  analytic : ∀ z ∈ D.region.U, AnalyticAt ℝ g z.1

namespace Label

variable (L : Label P Q m n)

variable [CompleteSpace Q]

def rule : L.D.Transfer (Input Q m n) where
  coeff v := L.C.coeff (L.g v.1,v.2)
  analytic_coeff v hv := by
    have hg := L.analytic _ ((L.D.mem_base _ _).mp hv).1
    have hc := L.C.analytic_coeff (L.g v.1,(L.D.times v).2)
    exact hc.comp_of_eq ((hg.comp_of_eq (analyticAt_fst (p := L.D.times v)) rfl).prod analyticAt_snd) rfl
  F := L.C.kernel.field L.f
  dom := L.C.domain L.O L.d L.G.cap
  solves _ h := by
    obtain ⟨ha,hz⟩ := L.C.admits L.O L.G L.sub L.pos h
    exact (ha.solve hz).1

def Relation (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ x ∈ U, L.D.Regular (p,x) V U ∧ ∀ u ∈ U, |L.D.state (p,x) u| ≤ L.R →
    fderiv ℝ (L.D.state (p,x)) u (V u) =
      L.C.velocity L.f (L.g (p,x)) (L.D.time (p,x) u) (L.D.state (p,x) u)*L.D.speed (p,x) V u

variable {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}

theorem matching (he : L.Relation p V U) : L.rule.Matches p V U := by
  intro x y hr ha
  let D := L.D
  let q := L.g (p,x)
  obtain ⟨h,hh⟩ := he _ hr.start
  let a := D.time (p,x) x
  let b := D.time (p,x) y
  let c := L.C.coeff (q,a,b)
  have hi : 0 < b-a := h.positive hr
  obtain ⟨hk,h₀⟩ := L.C.admits L.O L.G L.sub L.pos (v := (c,D.state (p,x) x)) ha
  obtain ⟨hval,hbound,_⟩ := hk.solve h₀
  refine h.exact_bounded hr hval hbound (fun u hu ht hz => ?_)
  let s := D.clock (p,x) (x,y) u
  have hs : a+(b-a)*s = D.time (p,x) u := by
    change a+(b-a)*((D.time (p,x) u-a)/(b-a)) = _
    rw [mul_div_cancel₀ _ hi.ne']
    ring
  have hv : (s,D.state (p,x) u) ∈ Strip L.R := ⟨ht,abs_le.mp hz⟩
  refine ⟨?_,(hk.regular hv).analytic hv⟩
  change (b-a)*fderiv ℝ (L.D.state (p,x)) u (V u) =
    L.C.kernel.field L.f (L.C.coeff (q,a,b),s,_) * _
  rw [L.C.field_eq,hs,hh _ hu hz,mul_assoc]

def Small (p : P) (x q : Plane) : Prop :=
  let a := L.g (p,x)
  let t := L.D.time (p,x) q
  ‖L.C.slow.physical a.1.2 a.2.2 t‖ < L.d ∧ ‖L.C.fast.physical a.2.1 a.2.2 t‖ < L.G.cap

theorem serves (S : Slots (Input Q m n) Z) (hr : Surface.Runs V U x y)
    (he : L.Relation p V U) (hE : (L.g (p,x)).1.1 ∈ L.O.U)
    (hc : L.C.slopes (L.g (p,x)).2.2) (hx : L.Small p x x) (hy : L.Small p x y)
    (hz : |L.D.state (p,x) x| < L.G.cap) :
    ∃ z, Nonempty (Physical (L.rule.graph S).anchored.rule p V (x,y) z) := by
  have h := (he _ hr.start).1
  refine L.rule.anchored S hr h (L.matching he)
    ((L.C.mem_domain L.O L.pos L.G.pos _).mpr ⟨hE,?_,?_,?_,hz⟩)
  · exact L.C.slow.coeff_bound hx.1 hy.1
  · exact L.C.fast.coeff_bound hx.2 hy.2
  exact L.C.on_graph (h.positive hr) hc

end Label
end
end Hilbert16.Interior.TwoClock

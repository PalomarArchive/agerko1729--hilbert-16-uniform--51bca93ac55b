module

public import Hilbert16.Interior.AnnulusData

@[expose] public section

/-! # Physical realization of the large-action annular rule H -/

namespace Hilbert16.Interior.Additive.Annulus

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

variable {P Q Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m n : ℕ}

structure Label (P Q : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (m n : ℕ) where
  S : Profile m
  E : Profile n
  β : Amplitudes n
  f : KernelArg (Ordinary Q m) n → ℝ
  O : Domain Q
  K : Set Q
  sub : O.U ⊆ K
  d : ℝ
  ρ : ℝ
  R : ℝ
  A : Kit f K d ρ R S E β
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1/2
  D : Frame (P × Plane)
  g : P × Plane → Info Q m n
  analytic : ∀ z ∈ D.region.U, AnalyticAt ℝ g z.1
  positive : ∀ z ∈ D.region.U, 0 < D.t z
  detune : ∀ z ∈ D.region.U, |(g z.1).2.2 / D.t z| < 1/2

namespace Label

variable (L : Label P Q m n)

theorem ready {p : P × Plane} {x y : Plane} (h : (p,x,y) ∈ L.D.base.U) :
    Positive ((L.g p).2.2,L.D.time p x,L.D.time p y) := by
  obtain ⟨hx,_,hl⟩ := (L.D.mem_base _ _).mp h
  exact ⟨L.positive _ hx,sub_pos.mp hl,L.detune _ hx⟩

variable [CompleteSpace Q]

def rule : L.D.Transfer (Arg Q m n) where
  coeff v := coeff L.S L.E L.β (L.g v.1,v.2)
  analytic_coeff v hv := by
    have hg := L.analytic _ ((L.D.mem_base _ _).mp hv).1
    have hc := analytic_coeff L.S L.E L.β (w := (L.g v.1,(L.D.times v).2)) (L.ready hv)
    exact hc.comp_of_eq ((hg.comp_of_eq (analyticAt_fst (p := L.D.times v)) rfl).prod analyticAt_snd) rfl
  F := (kernel L.S L.E L.β).field L.f
  dom := L.A.dom L.O L.δ
  solves _ h := by
    obtain ⟨ha,hz⟩ := L.A.admissible _ _ L.sub L.pos.le L.small h
    exact (ha.solve hz.le).1

def Relation (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ x ∈ U, L.D.Regular (p,x) V U ∧ ∀ u ∈ U, |L.D.state (p,x) u| ≤ L.R →
    fderiv ℝ (L.D.state (p,x)) u (V u) =
      velocity L.S L.E L.β L.f (L.g (p,x)) (L.D.time (p,x) u) (L.D.state (p,x) u)*L.D.speed (p,x) V u

variable {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}

theorem matching (he : L.Relation p V U) : L.rule.Matches p V U := by
  intro x y hr ha
  let D := L.D
  let q := L.g (p,x)
  obtain ⟨h,hh⟩ := he _ hr.start
  let a := D.time (p,x) x
  let b := D.time (p,x) y
  let c := coeff L.S L.E L.β (q,a,b)
  have hi : Positive (q.2.2,a,b) := L.ready (h.base hr)
  obtain ⟨hk,h₀⟩ := L.A.admissible _ _ L.sub L.pos.le L.small (x := (c,D.state (p,x) x)) ha
  obtain ⟨hval,hbound,_⟩ := hk.solve h₀.le
  refine h.exact_bounded hr hval hbound (fun u hu ht hz => ?_)
  let s := D.clock (p,x) (x,y) u
  have hs : a+(b-a)*s = D.time (p,x) u := by
    change a+(b-a)*((D.time (p,x) u-a)/(b-a)) = _
    rw [mul_div_cancel₀ _ (sub_pos.mpr hi.up).ne']
    ring
  have hv : (s,D.state (p,x) u) ∈ Strip L.R := ⟨ht,abs_le.mp hz⟩
  refine ⟨?_,(hk.regular hv).analytic hv⟩
  change (b-a)*fderiv ℝ (L.D.state (p,x)) u (V u) =
    (kernel L.S L.E L.β).field L.f (coeff L.S L.E L.β (q,a,b),s,_) * _
  rw [field_eq _ _ _ hi (show s ∈ Time from ht),hs,hh _ hu hz,mul_assoc]

def Small (p : P) (x q : Plane) : Prop :=
  let a := L.g (p,x)
  let t := L.D.time (p,x) q
  ‖(ListData.slow L.S).val a.1.2 a.2.2 t‖ < (ListData.slow L.S).cap L.A.slowCap ∧
    ‖(ListData.quick L.E L.β).val a.2.1 a.2.2 t‖ < (ListData.quick L.E L.β).cap L.A.fastCap

/-- Endpoint smallness is for the pure factors of the already
centred equation. The full physical state need only be small
at the input, and can be centred there at zero. -/
theorem serves (S : Slots (Arg Q m n) Z) (hr : Surface.Runs V U x y)
    (he : L.Relation p V U) (hE : (L.g (p,x)).1.1 ∈ L.O.U)
    (hq : L.A.low < L.D.time (p,x) x) (hd : |(L.g (p,x)).2.2 / L.D.time (p,x) x| < L.δ)
    (hx : L.Small p x x) (hy : L.Small p x y) (hz : |L.D.state (p,x) x| < L.A.G.cap) :
    ∃ z, Nonempty (Physical (L.rule.graph S).anchored.rule p V (x,y) z) := by
  have h := (he _ hr.start).1
  have hi := L.ready (h.base hr)
  refine L.rule.anchored S hr h (L.matching he) ((L.A.mem_dom _ _ _).mpr ⟨hE,?_,?_,?_,hz⟩)
  · exact (ListData.slow L.S).bound hi L.A.slow_pos hx.1 hy.1
  · exact (ListData.quick L.E L.β).bound hi L.A.fast_pos hx.2 hy.2
  exact (mem_domain _ _ L.pos.le).mpr ⟨hq,hi.lower_lt,hd⟩

end Label
end
end Hilbert16.Interior.Additive.Annulus

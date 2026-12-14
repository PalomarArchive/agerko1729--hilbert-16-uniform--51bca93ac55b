module

public import Hilbert16.Interior.LinkGrid

@[expose] public section

/-! # Signed extensions across the bounded ends of the two independent clocks -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Interior.Links.Relax
open Dulac
variable {Q : Type} {n : ℕ} (B : Damped Q n) (E : Profile n)

abbrev V := Damped.Independent
abbrev Point (Q : Type) (n : ℕ) := V Q n × ℝ
abbrev Coord (Q : Type) (n : ℕ) := Q × Amplitudes n × ℝ

def force (w : Coord Q n × Plane) :=
  w.1.2.2*(B.f (w.1.1,B.layers.val w.1.2.1 w.1.2.2 w.2.1,w.2.2) - B.f (w.1.1,0,w.2.2))

theorem velocity (hb : B.weighted = false) (x : V Q n) (t z : ℝ) :
    B.F (x,t,z) = -x.2.2.2*z + force B ((x.1,x.2.1,x.2.2.1),t,z) := by
  simp [Damped.F,Damped.encode,Damped.model,Model.field,Model.tensor,Model.reset,hb,Box.drop,force]

def flip (e : Bool) : Profile n := { E with endAt := fun i => if e then !E.endAt i else E.endAt i }

def adjust (e : Bool) (a : Amplitudes n) (L : ℝ) : Amplitudes n :=
  fun i => if e then a i*Real.exp (-(E.r i*L)) else a i

theorem flipped (e : Bool) (a : Amplitudes n) (L t : ℝ) :
    (flip E e).val (adjust E e a L) (if e then -L else L) t = E.val a L t := by
  cases e
  · rfl
  funext i
  simp only [Profile.val,flip,adjust,↓reduceIte,layer,mul_assoc,← Real.exp_add]
  cases E.endAt i <;> simp only [Bool.not_true,Bool.not_false,side,Bool.false_eq_true,↓reduceIte] <;>
    congr 2 <;> ring

def signed (e : Bool) : Model Q n :=
  { B.model with profiles := flip B.layers e, base := fun v => v.2.2.2 }

def param (e b : Bool) (w : V Q n) : Args Q n :=
  let L := w.2.2.1
  let W := w.2.2.2
  (w.1,adjust B.layers e w.2.1 L,![if e then -L else L, if b then -W else 0, 0,
    if e then -1 else 1, if b then 0 else W])

theorem fields (hb : B.weighted = false) (e b : Bool) (x : V Q n × Plane) :
    (signed B e).field (param B e b x.1,x.2) = B.F x := by
  obtain ⟨y,t,z⟩ := x
  rw [velocity B hb]
  simp [force,param,signed,Damped.model,Model.field,Model.tensor,Model.reset,hb,Box.drop,flipped]
  cases e <;> cases b <;> simp

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem regular (e : Bool) {K : Set Q} {ρ R : ℝ} (h : B.Regular K ρ R) :
    (signed B e).Regular K ρ R :=
  ⟨fun _ _ => analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd),(B.regular h).2⟩

theorem analytic (e b : Bool) (w : V Q n) : AnalyticAt ℝ (param B e b) w := by
  have hL : AnalyticAt ℝ (fun u : V Q n => u.2.2.1) w := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hW : AnalyticAt ℝ (fun u : V Q n => u.2.2.2) w := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have hA : AnalyticAt ℝ (fun u : V Q n => u.2.1) w := analyticAt_fst.comp analyticAt_snd
  have ha : AnalyticAt ℝ (fun u : V Q n => adjust B.layers e u.2.1 u.2.2.1) w := by
    cases e
    · exact hA
    exact AnalyticAt.pi fun i => (analyticAt_pi_iff.mp hA i).mul ((analyticAt_const.mul hL).neg.rexp')
  refine analyticAt_fst.prod (ha.prod (analyticAt_pi_iff.mpr ?_))
  intro i
  fin_cases i <;>
    first | exact analyticAt_const | (cases e <;> cases b <;> simp <;>
      first | exact hL | exact hW | exact hL.neg | exact hW.neg | exact analyticAt_const)

theorem signed_solves (hb : B.weighted = false) (e b : Bool) {w : Point Q n}
    {z : ℝ → ℝ} (h : Solves (signed B e).field (param B e b w.1,w.2) z) : Solves B.F w z := by
  refine ⟨h.1,fun t ht => ?_⟩
  obtain ⟨hd,ha⟩ := h.2 _ ht
  refine ⟨hd.congr_deriv (fields B hb e b (w.1,t,z t)),?_⟩
  exact (ha.comp_of_eq (((analytic B e b _).comp analyticAt_fst).prod analyticAt_snd) rfl).congr
    (.of_forall (fields B hb e b))

end Hilbert16.Interior.Links.Relax

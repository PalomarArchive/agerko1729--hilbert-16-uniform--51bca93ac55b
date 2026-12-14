module

public import Hilbert16.Interior.SceneComparable

@[expose] public section

/-! # Entry-centered independent transfer at a small annular gain -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Tiny
open Diagonal Dulac

variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)

abbrev Q := Space A.Q.X A.n
abbrev Param := Q A × ℝ

def kernel (w : KernelArg (Q A) A.n) :=
  Real.exp ((A.k:ℝ)*w.2.2)*A.f (Collect.recover A.β ((w.1,w.2.1),w.2.2))

def B := box (Collect.exponents A.r A.β 0) (Collect.nonzero A.r A.β 0) A.l (kernel A)

def args (w : Param A × ℝ) : Box.Params (Q A) A.n :=
  let v := Collect.initial A.r A.β 0 w.1.1 w.2
  (v.1,v.2,w.1.2*Real.exp ((A.k:ℝ)*w.2))

def target (p : RegularField d) := (A.a p,A.B p)

theorem analytic : AnalyticAt ℝ (B A).f ((A.point,0),0,0) := by
  let x : KernelArg (Q A) A.n := ((A.point,0),0,0)
  let q := fun w : KernelArg (Q A) A.n => ((w.1,w.2.1),w.2.2)
  have h : AnalyticAt ℝ q x := (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
    (analyticAt_snd.comp analyticAt_snd)
  exact (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)).rexp'.mul
    ((A.analytic.comp_of_eq (Collect.analytic_recover A.β _) (Collect.anchor A.β A.point 0)).comp_of_eq h rfl)

theorem analytic_args (w : Param A × ℝ) : AnalyticAt ℝ (args A) w := by
  have h : AnalyticAt ℝ (fun w : Param A × ℝ => Collect.initial A.r A.β 0 w.1.1 w.2) w :=
    (Collect.analytic_extract A.r A.β 0 _).comp ((Collect.analytic_slide A.β _).comp
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd))
  exact (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).prod
    ((analyticAt_snd.comp analyticAt_fst).mul (analyticAt_const.mul analyticAt_snd).rexp'))

def shift (w : Q A) (z : ℝ) := Collect.extract A.r A.β 0 (Collect.slide A.β w (-z))

theorem fields (x : Point (RegularField d)) (v : ℝ) :
    let a := args A (target A x.1,v)
    (a.1,(B A).X a (A.t x)) = shift A (A.current x) (A.v x-v) := by
  let w := Collect.initial A.r A.β 0 (A.a x.1) v
  have he := Collect.gather A.r A.β 0 (A.a x.1) v (A.t x) (A.v x) (A.v x-v) (by simp)
  exact Eq.trans (b := monomials (Collect.exponents A.r A.β 0) w (A.t x))
    (Prod.ext rfl (box_X _ _ _ _ w _ _)) he

theorem gain (x : Point (RegularField d)) (v : ℝ) :
    (B A).gain (args A (target A x.1,v)) (A.t x) = A.price x*Real.exp (-(A.k:ℝ)*(A.v x-v)) := by
  rw [show (B A).gain (args A (target A x.1,v)) (A.t x) = (A.B x.1*Real.exp ((A.k:ℝ)*v))*Real.exp ((A.l:ℝ)*A.t x)
      from box_gain _ _ _ _ (Collect.initial A.r A.β 0 (A.a x.1) v) _ _]
  simp only [Sheet.price,mul_assoc,← Real.exp_add]
  congr 2; ring

theorem equation (x : Point (RegularField d)) (v : ℝ) :
    let a := args A (target A x.1,v)
    (B A).gain a (A.t x)*(B A).f (a.1,(B A).X a (A.t x),A.v x-v) = A.ratio x := by
  let z := A.v x-v
  let a := args A (target A x.1,v)
  change (B A).gain a _*(Real.exp ((A.k:ℝ)*z)*A.f (Collect.recover A.β ((a.1,(B A).X a _),z))) = _
  rw [fields,shift,Collect.recover_slide,gain,Sheet.ratio]
  rw [← mul_assoc,mul_assoc (A.price x),← Real.exp_add]
  simp [z]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Domain (Q A)}
  {K : Set (Q A)} {ρ : ℝ} (G : (B A).Kit O K ρ ρ) (D : Frame P) (g : P →L[ℝ] Param A)

def label : Box.Label P (Q A) A.n where
  B := B A
  O := O
  K := K
  ρ := ρ
  R := ρ
  A := G
  D := D.centered
  g w := args A (g w.1,D.z w)
  analytic _w h := (analytic_args A _).comp
    (((g.analyticAt _).comp analyticAt_fst).prod (D.analytic_z _ ((mem_both _ _ _).mp h).1))

end Hilbert16.Interior.Scene.Tiny

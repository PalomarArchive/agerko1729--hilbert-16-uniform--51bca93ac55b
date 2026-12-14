module

public import Hilbert16.Interior.SceneMap

@[expose] public section

/-! # Transporting ambient derivatives into a local passage chart -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac

variable {α : Type} {U : Generic α} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def speed (f : Point α → ℝ) (x : Point α) (v : Plane) := fderiv ℝ (fun y => f (x.1,y)) x.2 v

theorem speed_neg (f : Point α → ℝ) (x : Point α) (v : Plane) : speed f x (-v) = -speed f x v :=
  map_neg _ _

def path (x v : Plane) (s : ℝ) := x + s • v

theorem path_zero (x v : Plane) : path x v 0 = x := by simp [path]

theorem path_deriv (x v : Plane) : HasDerivAt (path x v) v 0 := by
  unfold path
  simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x

theorem speed_of_path {f : Point α → ℝ} {x : Point α} {v : Plane} {a : ℝ}
    (ha : DifferentiableAt ℝ (fun y => f (x.1,y)) x.2)
    (h : HasDerivAt (fun s => f (x.1,path x.2 v s)) a 0) : speed f x v = a :=
  (ha.hasFDerivAt.comp_hasDerivAt_of_eq _ (path_deriv _ _) (path_zero ..).symm).unique h

def oriented (b : Bool) (V : Plane → Plane) := if b then V else -V

theorem analytic_oriented {d : ℕ} (a : RegularField d) (b : Bool) (q : Plane) :
    AnalyticAt ℝ (oriented b a.V) q := by
  have h := analytic_field a.val.1 a.val.2 q (mem_univ _)
  cases b
  · exact h.neg
  exact h

def transverse (t z : Point α → ℝ) (x : Point α) := ∃ v, speed t x v = 0 ∧ speed z x v ≠ 0

namespace Realization
variable {t z : Point α → ℝ} (A : Realization U (fun x => (t x,z x))) (g : P →L[ℝ] A.param.X)

def projectFrame (w : P × Plane) := (g w.1,w.2)

theorem analytic_projectFrame (w : P × Plane) : AnalyticAt ℝ (A.projectFrame g) w :=
  ((g.analyticAt _).comp analyticAt_fst).prod analyticAt_snd

def frame : Frame P where
  region := A.dom.pull (A.projectFrame g) (A.analytic_projectFrame g)
  t w := (A.read (A.projectFrame g w)).1
  z w := (A.read (A.projectFrame g w)).2
  analytic_t w h := analyticAt_fst.comp ((A.analytic _ h).comp (A.analytic_projectFrame g w))
  analytic_z w h := analyticAt_snd.comp ((A.analytic _ h).comp (A.analytic_projectFrame g w))

theorem framed [FiniteDimensional ℝ P] : Bridge.Framed (A.frame g) := by
  have hk (U : Set (P × Plane)) : Bridge.Formula U (A.projectFrame g) := (Bridge.Code.first.apply g).pair .second
  have hc := A.formula.comp (hk (A.frame g).region.U) (fun _ hx => hx)
  exact ⟨A.margins.pull (ha := A.analytic_projectFrame g) (hk _),hc.fst,hc.snd⟩

def agrees (x : Point α) := (A.pick x.1,x.2) ∈ A.dom.U ∧ A.read (A.pick x.1,x.2) = (t x,z x)

variable {a : α} {p : P} {S : Set Plane}

theorem matched (hp : g p = A.pick a) {x : Plane} (hx : A.agrees (a,x)) :
    (p,x) ∈ (A.frame g).region.U ∧ (A.frame g).time p x = t (a,x) ∧ (A.frame g).state p x = z (a,x) := by
  change (g p,x) ∈ A.dom.U ∧ (A.read (g p,x)).1 = _ ∧ (A.read (g p,x)).2 = _
  rw [hp,hx.2]
  exact ⟨hx.1,rfl,rfl⟩

theorem derivative (hp : g p = A.pick a) (ho : IsOpen S) (h : ∀ x ∈ S, A.agrees (a,x))
    {x : Plane} (hx : x ∈ S) (v : Plane) :
    fderiv ℝ ((A.frame g).time p) x v = speed t (a,x) v ∧
    fderiv ℝ ((A.frame g).state p) x v = speed z (a,x) v := by
  have he := (ho.eventually_mem hx).mono fun y hy => (A.matched g hp (h y hy)).2
  have ht : (A.frame g).time p =ᶠ[𝓝 x] fun y => t (a,y) := he.mono fun _ h => h.1
  have hz : (A.frame g).state p =ᶠ[𝓝 x] fun y => z (a,y) := he.mono fun _ h => h.2
  rw [ht.fderiv_eq,hz.fderiv_eq]
  exact ⟨rfl,rfl⟩

theorem regular {V : Plane → Plane} (hp : g p = A.pick a) (ho : IsOpen S)
    (h : ∀ x ∈ S, A.agrees (a,x)) (ha : AnalyticOnNhd ℝ V S)
    (ht : ∀ x ∈ S, 0 < speed t (a,x) (V x)) (hz : ∀ x ∈ S, transverse t z (a,x)) :
    (A.frame g).Regular p V S := by
  refine ⟨ho,fun x hx => (A.matched g hp (h x hx)).1,ha,fun x hx => ?_,fun x hx => ?_⟩
  · rw [Frame.speed,(A.derivative g hp ho h hx _).1]
    exact ht x hx
  obtain ⟨v,h₁,h₂⟩ := hz x hx
  obtain ⟨he,hf⟩ := A.derivative g hp ho h hx v
  exact ⟨v,he.trans h₁,hf.symm ▸ h₂⟩

end Realization
end Hilbert16.Interior.Scene

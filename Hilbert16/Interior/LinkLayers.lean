module

public import Hilbert16.Interior.LinkGrid

@[expose] public section

/-! # Complex representation of the real pure layer equation -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
open Transfer
variable {Q Y : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  (A : RealForm Q Y) {n : ℕ} {E : Profile n} (G : Unit E)

abbrev Param (Q : Type) (n : ℕ) := Q × (Fin n → ℝ) × ℝ
abbrev ComplexParam (Y : Type) (n : ℕ) := Y × (Fin n → ℂ) × ℂ
abbrev Phase (Q : Type) (n : ℕ) := (Q × ℝ) × (Fin n → ℝ) × ℝ
abbrev Shift (Y : Type) (n : ℕ) := (Y × ℂ) × (Fin n → ℂ) × ℂ

def param (n : ℕ) : RealForm (Param Q n) (ComplexParam Y n) :=
  A.prod ((RealForm.scalar.pi _).prod RealForm.scalar)

def phase (n : ℕ) : RealForm (Phase Q n) (Shift Y n) :=
  (A.prod RealForm.scalar).prod ((RealForm.scalar.pi _).prod RealForm.scalar)

def current (w : Shift (ComplexParam Y n) n) : Shift Y n := ((w.1.1.1,w.1.2),w.2)
def reset (w : Shift (ComplexParam Y n) n) : Shift Y n := ((w.1.1.1,w.1.2),0,w.2.2)

variable (R : Phase Q n → ℝ)

def W (w : Shift (ComplexParam Y n) n) :=
  ((phase A n).extension R (current w)-(phase A n).extension R (reset w))/(G.s:ℂ)

def initial (w : ComplexParam Y n) := w.2.2
def amplitudes (w : ComplexParam Y n) := w.2.1

theorem germ {p : Q} (h : ∀ t ∈ Time, AnalyticAt ℝ R ((p,t),0,0)) :
    Layer.Germ (A.toC p,0,0) (W A G R ∘ G.weights.pull amplitudes) (Layer.Weights.start initial) := by
  refine G.weights.germ (analyticAt_fst.comp analyticAt_snd) rfl (analyticAt_snd.comp analyticAt_snd) rfl ?_ ?_
  · intro t
    let x : Shift (ComplexParam Y n) n := (((A.toC p,0,0),ODE.clock t),0,0)
    have hg : AnalyticAt ℂ (fun w : Shift (ComplexParam Y n) n => (w.1.1.1,w.1.2)) x :=
      (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).prod (analyticAt_snd.comp analyticAt_fst)
    have ha := ((phase A n).extended (h t t.2)).1
    have hk : (phase A n).toC ((p,t),0,0) = ((A.toC p,ODE.clock t),0,0) := by
      change ((A.toC p,ODE.clock t),_,_) = _
      simp
    rw [hk] at ha
    exact ((ha.comp_of_eq (hg.prod analyticAt_snd) rfl).sub
      (ha.comp_of_eq (hg.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd))) rfl)).div
        analyticAt_const (by exact_mod_cast G.pos.ne')
  intro t
  exact .of_forall fun _ => by simp [W,current,reset]

abbrev Data (J : Set (ComplexParam Y n)) := Layer.Data J

theorem data {p : Q} (h : ∀ t ∈ Time, AnalyticAt ℝ R ((p,t),0,0)) :
    ∃ d > (0:ℝ), ∃ D : Data (ball (A.toC p,0,0) d),
      D.L.field = W A G R ∘ G.weights.pull amplitudes ∧ D.L.input = Layer.Weights.start initial :=
  (germ A G R h).exists_data

variable {J : Set (ComplexParam Y n)} {D : Data J}

theorem velocity (he : D.L.field = W A G R ∘ G.weights.pull amplitudes)
    (L : ℝ) (y : Param Q n) (s z : ℝ)
    (h : AnalyticAt ℝ R ((y.1,s),E.val y.2.1 L s,z)) (h₀ : AnalyticAt ℝ R ((y.1,s),0,z)) :
    D.velocity ((↑(G.s*L),(param A n).toC y),s,z) =
      (↑(L*(R ((y.1,s),E.val y.2.1 L s,z)-R ((y.1,s),0,z))):ℂ) := by
  let w := Layer.Data.arg (↑(G.s*L),(param A n).toC y)
  let v := G.weights.pull amplitudes (Layer.path w (↑(G.s*L)) s,z)
  have ht : current v = (phase A n).toC ((y.1,s),E.val y.2.1 L s,z) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact G.path (fun _ => rfl) L s
  have hz : reset v = (phase A n).toC ((y.1,s),0,z) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact (map_zero (RealForm.scalar.pi (Fin n)).toC).symm
  rw [Layer.Data.velocity,he]
  change (↑(G.s*L):ℂ) * W A G R v = _
  rw [W,ht,hz,((phase A n).extended h).2,((phase A n).extended h₀).2]
  have hn : (G.s:ℂ) ≠ 0 := by exact_mod_cast G.pos.ne'
  push_cast
  field_simp

end Hilbert16.Interior.Links

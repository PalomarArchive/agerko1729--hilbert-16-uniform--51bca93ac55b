module

public import Hilbert16.Insertion.SolveJets

@[expose] public section

/-! An ordered scalar solve over an arbitrary block of free
inputs. Only the estimates at its reference points are used. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {P V E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure Split (V E : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : (E × ℝ) ≃L[ℝ] V
  origin : V

namespace Split
variable (A : Split V E)

def read (y : E × ℝ) : V := A.origin + A.e y
def dir := A.e (0,1)
def plan (t : P × E → ℝ) (z : P × E) := (z.1,A.read (z.2,t z))

structure Regular (x : ℕ → P × E) (f : P × V → ℝ) (t : P × E → ℝ) : Prop where
  limit : ∃ c : ℝ, Tendsto (t ∘ x) atTop (𝓝 c)
  root : ∀ᶠ i in atTop, AnalyticAt ℝ t (x i)
  eqn : ∀ᶠ i in atTop, f ∘ A.plan t =ᶠ[𝓝 (x i)] 0
  core : Core (map (A.plan t ∘ x) atTop) f
  slope : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (Scales.diff f (0,A.dir) ∘ A.plan t ∘ x) atTop (𝓝 c)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem analytic {t : P × E → ℝ} {z : P × E} (ht : AnalyticAt ℝ t z) : AnalyticAt ℝ (A.plan t) z :=
  analyticAt_fst.prod (analyticAt_const.add ((A.e.analyticAt _).comp (analyticAt_snd.prod ht)))

abbrev of {B : Box} (A : B.Axis) : Split B.Y A.E := ⟨A.e,A.origin⟩

end Split

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem Core.refine {l m : Filter P} {f : P → V} (h : Core l f) (hm : m ≤ l) : Core m f :=
  ⟨h.analytic.filter_mono hm,fun k => (h.bound k).imp fun _ ht => ht.filter_mono hm⟩

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem Core.replace {l : Filter P} {f g : P → V} (h : Core l f) (he : ∀ᶠ z in l, f =ᶠ[𝓝 z] g) :
    Core l g := by
  refine ⟨(h.analytic.and he).mono fun _ h => h.1.congr h.2,fun k => ?_⟩
  obtain ⟨c,hc⟩ := h.bound k
  exact ⟨c,(hc.and he).mono fun _ h => (h.2.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds ▸ h.1⟩

variable {A : Split V E} {x y : ℕ → P × E} {f g : P × V → ℝ} {t : P × E → ℝ}

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Split.Regular.congr (h : A.Regular x f t) (he : ∀ᶠ i in atTop, f =ᶠ[𝓝 (A.plan t (x i))] g) :
    A.Regular x g t := by
  obtain ⟨d,hd,ht⟩ := h.slope
  refine ⟨h.limit,h.root,?_,h.core.replace he,d,hd,ht.congr' ?_⟩
  · filter_upwards [h.eqn,h.root,he] with i hi hu he
    exact EventuallyEq.trans ((A.analytic hu).continuousAt.eventually he.symm) hi
  exact he.mono fun _ hx => congrArg (fun d : P × V →L[ℝ] ℝ => d (0,A.dir)) hx.fderiv_eq


end Hilbert16.Insertion

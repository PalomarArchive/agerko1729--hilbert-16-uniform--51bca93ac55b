module

public import Hilbert16.Flags.ResponseRoot

@[expose] public section

/-! The local holomorphic equation determines one representative,
used at all orders and for all external families through the
same point. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}

open Reexpansion (compose)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ E]

variable [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    (K : X × Y → Y) (s : X) (t : Y)
open scoped Classical

def chosen : X → Y :=
  if h : AnalyticAt ℂ K (s,t) ∧ K (s,t) = 0 ∧ IsUnit (ds K (s,t))
  then (holomorphic_root h.1 h.2.1 h.2.2).choose else fun _ => t

@[simp] theorem chosen_here : chosen K s t s = t := by
  unfold chosen
  split
  · rename_i h
    exact (holomorphic_root h.1 h.2.1 h.2.2).choose_spec.1
  rfl

theorem chosen_hol : AnalyticAt ℂ (chosen K s t) s := by
  unfold chosen
  split
  · rename_i h
    exact (holomorphic_root h.1 h.2.1 h.2.2).choose_spec.2.1
  exact analyticAt_const

theorem chosen_regular (ha : AnalyticAt ℂ K (s,t)) (he : K (s,t) = 0) (hu : IsUnit (ds K (s,t))) :
    ∀ᶠ p in 𝓝 s,RegularAt K (chosen K s t) p := by
  unfold chosen
  split
  · exact (holomorphic_root ha he hu).choose_spec.2.2
  rename_i h
  exact (h ⟨ha,he,hu⟩).elim

variable {K L : ι → X × Y → Y}
def roots (L : ι → X × Y → Y) (x : ι → X) (f : ι → X → Y) (i : ι) :=
  chosen (L i) (x i) (f i (x i))

theorem Twin.chosen (ha : 0 < D.a) (hs : Indexed.Solved D x K f)
    (h₀ : Rate l D.U 0 (read f x)) (hf : ∀ᶠ i in l,ContDiffAt ℝ ↑(n+1) (f i) (x i))
    (he : ∀ᶠ i in l,AnalyticAt ℂ (L i) (x i,f i (x i)) ∧ L i (x i,f i (x i)) = 0)
    (hL : Twin D (n+1) (read (Reexpansion.graph f) x) K L) :
    Twin D (n+1) x f (roots L x f) := by
  let p := read (Reexpansion.graph f) x
  have hc : Compared l D.U D.a (fun i => ds (K i) (p i)) (fun i => ds (L i) (p i)) :=
    (hL.deriv.jets.clmComp (Indexed.Jets.const (ContinuousLinearMap.inr ℝ X Y))).value
  obtain ⟨hu,hi⟩ := hc.stability ha hs.unit hs.loss
  have ht : Indexed.Solved D x L (roots L x f) := by
    refine ⟨(he.and hu).mono (fun i h => chosen_regular _ _ _ h.1.1 h.1.2 h.2),?_⟩
    simp only [roots,chosen_here]
    exact hi.right
  exact Twin.implicit hs ht (funext fun _ => chosen_here _ _ _) h₀ hf
    (.of_forall fun i => (chosen_hol _ _ _).restrictScalars.contDiffAt) hL


end Hilbert16.Flags.Response

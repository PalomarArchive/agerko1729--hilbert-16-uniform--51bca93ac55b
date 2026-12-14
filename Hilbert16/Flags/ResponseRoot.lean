module

public import Hilbert16.Flags.ResponseProxy
public import Hilbert16.Flags.IndexedStability
public import Hilbert16.Flags.ResponseGerm

@[expose] public section

/-! A regular root of a moving equation inherits holomorphic
representatives. The representative equation has exactly the
same zero at the test point. Perturbation controls its inverse
before implicit differentiation is used. -/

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
    {K : ι → X × Y → Y}

theorem Proxy.implicit (ha : 0 < D.a) (hs : Indexed.Solved D x K f)
    (h₀ : Rate l D.U 0 (read f x)) (hf : ∀ᶠ i in l,ContDiffAt ℝ ↑(n+1) (f i) (x i))
    (hK : Proxy D (n+1) (read (Reexpansion.graph f) x) K) : Proxy D (n+1) x f := by
  classical
  let p := read (Reexpansion.graph f) x
  obtain ⟨L,he,han,hL⟩ := hK
  have hc : Compared l D.U D.a (fun i => ds (K i) (p i)) (fun i => ds (L i) (p i)) :=
    (hL.deriv.jets.clmComp (Indexed.Jets.const (ContinuousLinearMap.inr ℝ X Y))).value
  obtain ⟨hu,hi⟩ := hc.stability ha hs.unit hs.loss
  let good := fun i => AnalyticAt ℂ (L i) (p i) ∧ L i (p i) = 0 ∧ IsUnit (ds (L i) (p i))
  have hg : ∀ᶠ i in l, good i := by
    filter_upwards [han,hs.regular,hu] with i hh hr hd
    exact ⟨hh,(congrFun he i).trans (hr.self_of_nhds.eqn.self_of_nhds),hd⟩
  have solvable (i : ι) : ∃ t : X → Y, t (x i) = f i (x i) ∧
      (good i → AnalyticAt ℂ t (x i) ∧ ∀ᶠ z in 𝓝 (x i),RegularAt (L i) t z) := by
    by_cases h : good i
    · obtain ⟨w,hw,hwa,he⟩ := holomorphic_root (p := x i) (b := f i (x i)) h.1 h.2.1 h.2.2
      exact ⟨w,hw,fun _ => ⟨hwa,he⟩⟩
    exact ⟨f i,rfl,fun h' => (h h').elim⟩
  choose t heq ht using solvable
  have ho := hg.mono fun i h => (ht i h).1
  have st : Indexed.Solved D x L t := ⟨hg.mono fun i h => (ht i h).2,by simp only [heq]; exact hi.right⟩
  exact ⟨t,funext heq,ho,Twin.implicit hs st (funext heq) h₀ hf
    (ho.mono fun _ h => h.restrictScalars.contDiffAt) hL⟩


end Hilbert16.Flags.Response

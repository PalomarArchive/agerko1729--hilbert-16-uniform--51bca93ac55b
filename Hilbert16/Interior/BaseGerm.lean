module

public import Hilbert16.Interior.RootCluster

@[expose] public section

/-!
# Bounded analytic profiles over a moving scalar base

An ultrafilter represents a simultaneous choice of limiting
parameters and clock values. The clock is the distance to a
reference coordinate. Only finitely many monomial profiles
occur in each witness, and all extend to a common limit.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Base

structure Setting (α X : Type) where
  parameter : X → α
  variableAt : X → ℝ
  reference : X → ℝ
  filter : Ultrafilter X
  distinct : ∀ᶠ x in filter, variableAt x ≠ reference x
  nearest : ∀ c : α → ℝ, ∀ᶠ x in filter, |variableAt x-reference x| ≤ |variableAt x-c (parameter x)|

structure Term (α : Type) where
  coefficient : α → ℝ → ℂ
  weight : ℚ

variable {α X : Type} (F : Setting α X)

def Setting.clock (x : X) := |F.variableAt x-F.reference x|

theorem Setting.positive : ∀ᶠ x in F.filter, 0 < F.clock x :=
  F.distinct.mono fun _ h => abs_pos.mpr (sub_ne_zero.mpr h)

def Term.eval (t : Term α) (p : α) (r τ : ℝ) := t.coefficient p r * ↑(τ^(t.weight:ℝ))

def value (t : Term α) (x : X) := t.eval (F.parameter x) (F.reference x) (F.clock x)

def profile {ι : Type} (t : ι → Term α) (x : X) (i : ι) := value F (t i) x

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def Germ (z : X → V) (w : V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (t : ι → Term α) (p : ι → ℂ) (f : (ι → ℂ) → V),
    Tendsto (profile F t) F.filter (𝓝 p) ∧ AnalyticAt ℝ f p ∧ f p = w ∧
    ∀ᶠ x in F.filter, z x = f (profile F t x)

namespace Germ

variable {F} {z z' : X → V} {u : X → W} {w : V} {v : W}

theorem congr (h : Germ F z w) (he : ∀ᶠ x in F.filter, z x = z' x) : Germ F z' w := by
  obtain ⟨ι,inst,t,p,f,hp,hf,hw,hz⟩ := h
  exact ⟨ι,inst,t,p,f,hp,hf,hw,(hz.and he).mono fun _ h => h.2.symm.trans h.1⟩

theorem limit (h : Germ F z w) : Tendsto z F.filter (𝓝 w) := by
  obtain ⟨ι,inst,t,p,f,hp,hf,rfl,hz⟩ := h
  exact (hf.continuousAt.tendsto.comp hp).congr' (hz.mono fun _ h => h.symm)

theorem const (F : Setting α X) (w : V) : Germ F (fun _ => w) w :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun _ => w,
    tendsto_pi_nhds.mpr (fun i => nomatch i),analyticAt_const,rfl,.of_forall fun _ => rfl⟩

theorem comp (h : Germ F z w) {g : V → W} (hg : AnalyticAt ℝ g w) :
    Germ F (fun x => g (z x)) (g w) := by
  obtain ⟨ι,inst,t,p,f,hp,hf,rfl,hz⟩ := h
  exact ⟨ι,inst,t,p,g ∘ f,hp,hg.comp hf,rfl,hz.mono fun _ h => congrArg g h⟩

theorem pair (h : Germ F z w) (h' : Germ F u v) : Germ F (fun x => (z x,u x)) (w,v) := by
  obtain ⟨ι,inst,t,p,f,hp,hf,rfl,hz⟩ := h
  obtain ⟨κ,inst',s,q,g,hq,hg,rfl,hu⟩ := h'
  let a : (ι ⊕ κ → ℂ) → (ι → ℂ) := fun x i => x (.inl i)
  let b : (ι ⊕ κ → ℂ) → (κ → ℂ) := fun x i => x (.inr i)
  let e : ι ⊕ κ → ℂ := Sum.elim p q
  have ha : AnalyticAt ℝ a e := AnalyticAt.pi fun i =>
    (ContinuousLinearMap.proj (.inl i : ι ⊕ κ) : (ι ⊕ κ → ℂ) →L[ℝ] ℂ).analyticAt _
  have hb : AnalyticAt ℝ b e := AnalyticAt.pi fun i =>
    (ContinuousLinearMap.proj (.inr i : ι ⊕ κ) : (ι ⊕ κ → ℂ) →L[ℝ] ℂ).analyticAt _
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim t s,e,fun x => (f (a x),g (b x)),?_,?_,rfl,?_⟩
  · refine tendsto_pi_nhds.mpr fun i => ?_
    cases i with
    | inl i => exact tendsto_pi_nhds.mp hp i
    | inr i => exact tendsto_pi_nhds.mp hq i
  · exact ((show AnalyticAt ℝ f (a e) from hf).comp ha).prod
      ((show AnalyticAt ℝ g (b e) from hg).comp hb)
  filter_upwards [hz,hu] with x he hu
  rw [he,hu]
  rfl

theorem term {t : Term α} {w : ℂ} (ht : Tendsto (value F t) F.filter (𝓝 w)) :
    Germ F (value F t) w :=
  ⟨Unit,inferInstance,fun _ => t,fun _ => w,fun p => p (),
    tendsto_pi_nhds.mpr (fun _ => ht),
    (ContinuousLinearMap.proj () : (Unit → ℂ) →L[ℝ] ℂ).analyticAt _,rfl,.of_forall fun _ => rfl⟩

theorem boundedTerm {t : Term α} {C : ℝ} (ht : ∀ᶠ x in F.filter, ‖value F t x‖ ≤ C) :
    ∃ w, Germ F (value F t) w := by
  have hm : Metric.closedBall 0 C ∈ F.filter.map (value F t) := by
    change ∀ᶠ x in F.filter, dist (value F t x) 0 ≤ C
    simpa using ht
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
  exact ⟨w,term hw⟩

end Germ
end Hilbert16.Interior.Base

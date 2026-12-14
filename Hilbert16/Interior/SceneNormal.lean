module

public import Hilbert16.Interior.SceneDominant
public import Hilbert16.Interior.ScenePoles

@[expose] public section

/-! # Coefficient normalization with pole separation -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac

variable {α : Type} {U : Generic α} {V : α → Plane → Plane} {m : ℕ}

structure Stationary (U : Generic α) (V : α → Plane → Plane) where
  m : ℕ
  A : Field U m
  motion : A.trueFor V
  valid : ∀ᶠ x in U.filter, A.valid (project x) (A.state.sample x)
  vanishes : ∀ᶠ z in U.base, A.num z = 0

def ready (U : Generic α) (V : α → Plane → Plane) := Nonempty (Stationary U V) ∨ resolved U V

namespace Field
variable (A : Field U m) {i k : Fin (m+1)}
  (hi : ∀ᶠ z in U.base, A.num z i ≠ 0) (hk : ∀ᶠ z in U.base, A.den z k ≠ 0)

def normal : Field U m where
  clock := A.clock
  state := A.state
  gain z := A.gain z*A.num z i/A.den z k
  num z := (A.num z i)⁻¹ • A.num z
  den z := (A.den z k)⁻¹ • A.den z
  hg := (A.hg.mul (A.hn i)).div (A.hd k)
  hn j := (A.hn i).inv.mul (A.hn j)
  hd j := (A.hd k).inv.mul (A.hd j)
  real := by
    filter_upwards [A.real] with z h
    refine ⟨by simp [h.1,h.2.1 i,h.2.2 k],fun j => ?_,fun j => ?_⟩
    · simp [h.2.1 i,h.2.1 j]
    simp [h.2.2 k,h.2.2 j]
  active := by
    filter_upwards [A.active,hi,hk] with z h hi hk
    exact div_ne_zero (mul_ne_zero h hi) hk

theorem normal_true (h : A.trueFor V) : (A.normal hi hk).trueFor V := by
  refine equation.restrict h ?_
  filter_upwards [hi,hk] with z hi' hk' t ht
  simp only [valid,value,normal,eval_smul] at ht ⊢
  have h' := right_ne_zero_of_mul ht
  exact ⟨h',by field_simp⟩

def separated := ∀ᶠ x in U.filter, Apart (A.den (project x)) (A.state.sample x)

theorem supported (h : A.separated) : ∀ᶠ x in U.filter, A.valid (project x) (A.state.sample x) := by
  filter_upwards [h,A.state.nonzero] with x h he hh
  have := h _ hh
  simp [he] at this

theorem active_den (h : A.separated) : ∀ᶠ z in U.line, A.den z ≠ 0 := by
  change ∀ᶠ x in U.filter, A.den (project x) ≠ 0
  filter_upwards [A.supported h] with x h he
  simp [valid,poly,he] at h

theorem zero_case (h : A.trueFor V) (ha : A.separated) (hn : ¬ ∀ᶠ z in U.line, A.num z ≠ 0) :
    Nonempty (Stationary U V) := by
  have he := (Ultrafilter.eventually_not.mpr hn).mono fun _ h => not_not.mp h
  have hv (k) := (A.hn k).control.lift_zero (he.mono fun _ h => congrFun h k)
  exact ⟨⟨m,A,h,A.supported ha,(eventually_all.mpr hv).mono fun _ h => funext h⟩⟩

theorem normal_node (h : A.trueFor V) (ha : A.separated) {t : ℝ} (ht : t ≠ 0)
    (hs : Tendsto A.state.sample U.filter (𝓝 t)) : ready U V := by
  by_cases hn : ∀ᶠ z in U.line, A.num z ≠ 0
  swap
  · exact .inl (A.zero_case h ha hn)
  obtain ⟨i,n,hi,hn',hn⟩ := normal_limit hn
  obtain ⟨k,d,hk,hd',hd⟩ := normal_limit (A.active_den ha)
  let B := A.normal ((A.hn i).control.lift_ne hi) ((A.hd k).control.lift_ne hk)
  have he : B.separated := by
    filter_upwards [ha,show ∀ᶠ x in U.filter, A.den (project x) k ≠ 0 from hk] with x hx hh w hw
    rw [show B.den _ = (A.den (project x) k)⁻¹ • A.den (project x) from rfl,eval_smul] at hw
    exact hx w ((mul_eq_zero.mp hw).resolve_left (inv_ne_zero hh))
  have hl : d ≠ 0 := by intro h; simp [h] at hd'
  have hp := Apart.regular he (show Tendsto (B.den ∘ project) U.filter (𝓝 d) from hd) hs hl ht
  let N : B.Node := ⟨n,d,t,by intro h; simp [h] at hn',hp,hn,hd,hs⟩
  exact .inr (N.resolve (A.normal_true _ _ h))

end Field
end Hilbert16.Interior.Scene


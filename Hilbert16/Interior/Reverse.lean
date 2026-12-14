module

public import Hilbert16.Assembly.System

@[expose] public section

/-!
# Serving a passage in the opposite orientation (§13.8)

A rule in the damped direction can be used against
physical time. The scalar differential remains nonzero
and the full auxiliary graph block is retained.
-/

namespace Hilbert16.Assembly

open Dulac Filter Set Function
open scoped Topology

noncomputable section

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def swap : Ends →L[ℝ] Ends :=
  (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)

def flipAux : Ends × Z →L[ℝ] Ends × Z :=
  (swap.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

def flipAll : P × Ends × Z →L[ℝ] P × Ends × Z :=
  (ContinuousLinearMap.fst ℝ _ _).prod (flipAux.comp (ContinuousLinearMap.snd ℝ _ _))

def flipRule (R : Rule P Z) : Rule P Z where
  dom := R.dom.pull flipAll (flipAll (P := P) (Z := Z)).analyticAt
  f := R.f ∘ flipAll
  analytic _ h := (R.analytic _ h).comp ((flipAll (P := P) (Z := Z)).analyticAt _)

variable {R : Rule P Z} {p : P} {u : Z} {V : Plane → Plane} {x y : Plane} {U : Set Plane}

theorem reverse_run (h : Surface.Runs V U x y) : Surface.Runs (-V) U y x := by
  obtain ⟨T,γ,hT,h₀,h₁,hd⟩ := h
  refine ⟨T,fun t => γ (T-t),hT,by simp [h₁],by simp [h₀],fun t ht => ?_⟩
  obtain ⟨hf,hm⟩ := hd (T-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact ⟨by simpa [comp_def] using hf.scomp t ((hasDerivAt_id' t).const_sub T),hm⟩

def Physical.flip (h : Physical R p (-V) (y,x) u) : Physical (flipRule R) p V (x,y) u where
  inside := h.inside
  graph := h.graph
  regular := h.regular
  U := h.U
  open_U := h.open_U
  passage := by simpa using reverse_run h.passage
  residual := h.residual ∘ swap
  analytic := h.analytic.comp_of_eq (swap.analyticAt _) rfl
  nonzero := by
    intro he
    have hd := (h.analytic.differentiableAt.hasFDerivAt.comp (x,y) swap.hasFDerivAt).fderiv
    rw [hd] at he
    apply h.nonzero
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun he (swap v)
  reduced := by
    have hc : Tendsto flipAux (𝓝 ((x,y),u)) (𝓝 ((y,x),u)) := (flipAux (Z := Z)).continuous.continuousAt
    exact hc.eventually h.reduced
  vanishes := by
    have hc : Tendsto swap (𝓝 (x,y)) (𝓝 (y,x)) := swap.continuous.continuousAt
    filter_upwards [hc.eventually h.vanishes] with b hb hR
    exact hb (reverse_run hR)

end
end Hilbert16.Assembly

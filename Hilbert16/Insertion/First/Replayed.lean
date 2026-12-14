module

public import Hilbert16.Insertion.First.Derivative
public import Hilbert16.Insertion.First.Trials

@[expose] public section

/-! Recover the entire ambient derivative of an ordinary
replay using just the derivative of its projection to the
calling variables. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)

namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)

namespace Return
variable {P} (S : P.Return)

variable {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} {l : Filter ι} {U : Floor l} {z : ι → V} {τ : ι → ℕ}
    (hτ : Tendsto τ l atTop) {g : V → S.Y.points} {b : (C.upper W).Inputs → E}
    (q : E →L[ℝ] H)

include hτ in
theorem project_control {p : ι → S.Y.points} (hp : p =ᶠ[l] S.Y.box.atHit ∘ τ)
    (hv : U.Visible (S.width ∘ p)) :
    Controls U (fderiv ℝ S.p ∘ p) (fun _ => ContinuousLinearMap.id ℝ S.Y.points) := by
  have hw := (S.controls S.floor.visible_r).pull hτ
  have h' := (hw.transfer (hv.congr (hp.fun_comp S.width))).congr (hp.symm.fun_comp (fderiv ℝ S.project)) .rfl
  exact Controls.post_equiv P.read h'
    (((S.Y.box.hits.comp hτ).congr' hp.symm).eventually S.affine.slope.diff)

abbrev index := P.τ ∘ S.τ
theorem index_inc : StrictMono S.index := P.inc.comp S.inc

include hτ in
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem project_anchor (hp : g ∘ z =ᶠ[l] S.Y.box.atHit ∘ τ) : S.p ∘ g ∘ z =ᶠ[l] x ∘ S.index ∘ τ :=
  (hp.fun_comp S.p).trans (hτ.eventually S.anchor)

abbrev original := (C.upper W).original ∘ S.p

include hτ in
theorem replay_control {N : HitFloor}
    (hp : g ∘ z =ᶠ[l] S.Y.box.atHit ∘ τ) (hg : ∀ᶠ i in l, DifferentiableAt ℝ g (z i))
    (hv : U.Visible (S.width ∘ g ∘ z)) (hw : U.Visible (N.r ∘ S.index ∘ τ))
    (hb : Core ((C.upper W).ranges c) b)
    (hc : Controls N (fun i => (C.upper W).original.prod (q.comp (fderiv ℝ b (x i))))
      (fun _ => ContinuousLinearMap.id ℝ _))
    (hz : ∀ᶠ i in l, q ∘ b ∘ S.p ∘ g =ᶠ[𝓝 (z i)] 0) :
    Controls U (fderiv ℝ (S.original ∘ g) ∘ z) (fderiv ℝ g ∘ z) := by
  have ht := (S.Y.box.hits.comp hτ).congr' hp.symm
  have hd : ∀ᶠ i in l, DifferentiableAt ℝ S.p (g (z i)) := ht.eventually S.presence.slope.diff
  have hj := (S.arrives.comp ht).eventually hb.slope.diff
  have he := S.project_anchor hτ hp
  have ha : Controls U (fun i => (C.upper W).original.prod (q.comp (fderiv ℝ b (S.p (g (z i))))))
      (fun _ => ContinuousLinearMap.id ℝ _) := by
    apply ((hc.pull (S.index_inc.tendsto_atTop.comp hτ)).transfer hw).congr _ .rfl
    exact he.symm.fun_comp fun t => (C.upper W).original.prod (q.comp (fderiv ℝ b t))
  have hk : ∀ᶠ i in l, DifferentiableAt ℝ (S.p ∘ g) (z i) :=
    (hd.and hg).mono fun _ h => h.1.comp _ h.2
  have hu := Controls.section_zero (C.upper W).original q hk hj hz ha
  exact hu.backward hg hd (S.project_control hτ hp hv)
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre

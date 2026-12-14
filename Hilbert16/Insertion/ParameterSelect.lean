module

public import Hilbert16.Insertion.ParameterSolve
public import Hilbert16.Insertion.RelativeWidth
public import Hilbert16.Insertion.DirectExit

@[expose] public section

/-! Choose a bounded parameter using the width at the original hit. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)

theorem realize_hit : ∀ᶠ i in atTop, realize C (A.rest.atHit i,A.w F m i) = B.atHit i := by
  filter_upwards [C.chart.anchor A.rest.hits A.z_limit (Axis.w_limit C)] with i hi
  unfold realize
  simp only [comp_apply,Axis.w,hi.2]
  exact Prod.ext rfl (A.read_coords _)

theorem selectParameter (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) (ha : 0 < a)
    {σ : ℕ → ℕ} (hs : StrictMono σ) {v : ℝ}
    (hv : Tendsto (fun i => A.w F m (σ i) / baseWidth C G a (A.rest.atHit (σ i))) atTop (𝓝 v)) :
    ∃ P : Parameter, ∀ᶠ i in atTop, P.u i = A.w F m (P.σ i) / G.W.monomial a (B.atHit (P.σ i)) := by
  have hr := relative_base C hg hf ha (A.rest.hits.comp hs.tendsto_atTop)
    ((Axis.w_limit C).comp hs.tendsto_atTop) hv
  have he := hv.div hr one_ne_zero
  rw [div_one] at he
  let u := fun i => A.w F m (σ i) / G.W.monomial a (B.atHit (σ i))
  have ht : Tendsto u atTop (𝓝 v) := by
    refine he.congr' ?_
    filter_upwards [hs.tendsto_atTop.eventually (realize_hit C)] with i hi
    change _ / baseWidth C G a (A.rest.atHit (σ i)) /
      (G.W.monomial a (realize C (A.rest.atHit (σ i),A.w F m (σ i))) /
        baseWidth C G a (A.rest.atHit (σ i))) = _
    rw [hi,div_div_div_cancel_right₀ (show baseWidth C G a _ ≠ 0 from (G.W.pos _ _).ne')]
  exact ⟨⟨σ,hs,u,v,ht⟩,Eventually.of_forall fun _ => rfl⟩

end Hilbert16.Insertion

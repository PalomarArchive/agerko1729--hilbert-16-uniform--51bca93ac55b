module

public import Hilbert16.Insertion.ParameterLift
public import Hilbert16.Insertion.RecoveryCost

@[expose] public section

/-! Recovering the ratio variable and controlling the transition matrix. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  {P : Parameter} (V : Parameter.Solution P G a C)

def back (_V : P.Solution G a C) (q : B.X × B.Y) : (P.axis A).rest.X × (P.axis A).rest.Y :=
  (q.1,(A.coords q.2).1,pivot C q / G.W.monomial a q)

theorem recover : ∀ᶠ z in (P.axis A).rest.ranges, V.back ∘ V.project =ᶠ[𝓝 z] id := by
  filter_upwards [V.same] with z hz
  filter_upwards [hz] with y hy
  have hu : pivot C (V.project y) / V.width y = y.2.2 := by
    rw [show pivot C (V.project y) = _ from hy,V.height_eq,mul_div_cancel_left₀ _ (V.positive y).ne']
  have hv : (A.coords (V.project y).2).1 = y.2.1 := by
    change (A.coords (A.read (y.2.1,_))).1 = _
    rw [A.coords_read]
  exact Prod.ext rfl (Prod.ext hv hu)

theorem back_jet {q : B.X × B.Y} (h : DifferentiableAt ℝ (pivot C / G.W.monomial a) q) :
    HasFDerivAt V.back ((ContinuousLinearMap.fst ℝ B.X B.Y).prod
      (((ContinuousLinearMap.fst ℝ A.E ℝ).comp (A.e.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ B.X B.Y))).prod (fderiv ℝ (pivot C / G.W.monomial a) q))) q := by
  have ht := (ContinuousLinearMap.snd ℝ B.X B.Y).hasFDerivAt (x := q)
  have hu := A.e.symm.hasFDerivAt.comp q (ht.sub_const A.origin)
  exact (ContinuousLinearMap.fst ℝ B.X B.Y).hasFDerivAt.prodMk (hu.fst.prodMk h.hasFDerivAt)

private theorem pair {L : HitFloor} {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] (k : B.X × B.Y →L[ℝ] E)
    {j : ℕ → B.X × B.Y →L[ℝ] J} (hj : L.Moderate j) : L.Moderate (fun i => k.prod (j i)) :=
  ((Floor.moderate_const k).prodMk hj).of_le (Eventually.of_forall fun _ => by rw [ContinuousLinearMap.opNorm_prod])

set_option maxHeartbeats 400000 in
theorem back_cost (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) {L : HitFloor}
    {p : ℕ → B.X × B.Y} (hp : Tendsto p atTop B.ranges) (hv : L.Visible (G.W.monomial a ∘ p)) :
    L.Moderate (fderiv ℝ V.back ∘ p) ∧ ∀ᶠ i in atTop, DifferentiableAt ℝ V.back (p i) := by
  have ha : ∀ᶠ i in atTop, DifferentiableAt ℝ (pivot C) (p i) ∧
      DifferentiableAt ℝ (G.W.monomial a) (p i) ∧ G.W.monomial a (p i) ≠ 0 := by
    filter_upwards [hp.eventually hf.diff,hp.eventually G.smooth] with i hi hu
    refine ⟨hi,?_,(G.W.pos _ _).ne'⟩
    rw [G.mono]
    exact ((D.monomial_analytic _ _).comp hu).differentiableAt
  have hd : L.Moderate (fderiv ℝ (pivot C / G.W.monomial a) ∘ p) :=
     Floor.quotient_derivative (Floor.moderate_of_limit ((A.root_contact C).base.comp hp))
    (show L.Visible (G.W.monomial a ∘ p) from hv) (hf.moderate hp)
    (Floor.moderate_of_limit ((StateGraph.monomial_slope hg V.pos).comp hp)) ha
  have hi : ∀ᶠ i in atTop, DifferentiableAt ℝ (pivot C / G.W.monomial a) (p i) := by
    filter_upwards [ha] with i hi
    rw [div_eq_mul_inv]
    exact hi.1.mul (hi.2.1.inv hi.2.2)
  have hb := hi.mono fun _ h => V.back_jet h
  let k := (ContinuousLinearMap.fst ℝ A.E ℝ).comp (A.e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ B.X B.Y))
  let j := fderiv ℝ (pivot C / G.W.monomial a) ∘ p
  let s := fun i => k.prod (j i)
  let t := fun i => (ContinuousLinearMap.fst ℝ B.X B.Y).prod (s i)
  have hs : L.Moderate s := pair (B := B) (L := L) k (j := j) hd
  have ht : L.Moderate t := pair (B := B) (L := L) (ContinuousLinearMap.fst ℝ B.X B.Y) (j := s) hs
  have heq : t =ᶠ[atTop] fderiv ℝ V.back ∘ p := hb.mono fun _ hi => hi.fderiv.symm
  have he := ht.congr heq
  exact ⟨he,hb.mono fun _ h => h.differentiableAt⟩

theorem inverse_bound (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) {L : HitFloor}
    (hv : L.Visible (V.width ∘ (P.axis A).rest.atHit)) :
    Controls L (fderiv ℝ V.project ∘ (P.axis A).rest.atHit) (fun _ => ContinuousLinearMap.id ℝ _) := by
  let p := V.project ∘ (P.axis A).rest.atHit
  have hp : Tendsto p atTop B.ranges := V.goes.comp (P.axis A).rest.hits
  obtain ⟨he,hb⟩ := V.back_cost hg hf hp hv
  refine ((Controls.refl (fderiv ℝ V.project ∘ (P.axis A).rest.atHit)).post he).congr .rfl ?_
  filter_upwards [hb,(P.axis A).rest.hits.eventually V.recover,(P.axis A).rest.hits.eventually V.smooth]
    with i hi hr hs
  exact ((hi.hasFDerivAt.comp ((P.axis A).rest.atHit i) hs.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
    hr.symm).unique (hasFDerivAt_id _)

end Hilbert16.Insertion.Parameter.Solution

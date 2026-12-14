module

public import Hilbert16.Continuation.Sheet
public import Hilbert16.Continuation.Substitute
public import Hilbert16.Continuation.Path

@[expose] public section

/-!
# Releasing a regular root in a differential system

The graph equations fix the original arguments and the inverse
Jacobian. Projection is locally one-to-one even if the implicit
equation has other regular branches far from the selected one.
-/

noncomputable section
open Filter Set Function Topology
open scoped ContDiff
namespace Hilbert16.Sheet

variable {P E X : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {F : P × E → E} {s : P → E} {U : Set P} {W : Set (P × E)}
  (L : Sheet U W F s) {p : P} {q : X →L[ℝ] P}

include L in
theorem local_unique (hp : p ∈ U) :
    ∀ᶠ w in 𝓝 (p,s p), w.1 ∈ U ∧ (F w = 0 → s w.1 = w.2) := by
  have ha : ContDiffAt ℝ ω F (p,s p) := (L.analytic _ (L.graph _ hp)).contDiffAt
  let A := ds F (p,s p)
  have hu := L.regular p hp
  have hb : Injective A := by
    apply Function.LeftInverse.injective (g := ⇑(Ring.inverse A))
    intro v
    exact congrArg (fun Q : E →L[ℝ] E => Q v) (Ring.inverse_mul_cancel _ hu)
  have hi : A.IsInvertible :=
    ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hb,LinearMap.injective_iff_surjective.mp hb⟩).toContinuousLinearEquiv,rfl⟩
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let t := ha.implicitFunction hn hi
  have h : ∀ᶠ w in 𝓝 (p,s p), F w = 0 ↔ t w.1 = w.2 := by
    simpa only [L.solves p hp] using ha.eventually_apply_eq_iff_implicitFunction hn hi
  have hs : ContinuousAt (fun y => (y,s y)) p := continuousAt_id.prodMk (L.branch p hp).continuousAt
  have hs' : ∀ᶠ y in 𝓝 p, y ∈ U ∧ t y = s y := by
    filter_upwards [L.openSet.eventually_mem hp,hs.eventually h] with y hy ht
    exact ⟨hy,ht.mp (L.solves _ hy)⟩
  filter_upwards [h,continuousAt_fst.eventually hs'] with w hw he
  exact ⟨he.1,fun hv => he.2.symm.trans (hw.mp hv)⟩

abbrev Ambient (X P E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := X × Space P E

def project : Ambient X P E →L[ℝ] P × E :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

def residual (F : P × E → E) (q : X →L[ℝ] P) (w : Ambient X P E) : Space P E :=
  ((w.2.1.1 - q w.1, F w.2.1), w.2.2.comp (ds F w.2.1) - ContinuousLinearMap.id ℝ E)

theorem polynomial : JetPoly F project (residual F q) := by
  let π := project (X := X) (P := P) (E := E)
  have hB : JetPoly F π (fun z => z.2.2) :=
    JetPoly.linear ((ContinuousLinearMap.snd ℝ (P × E) (E →L[ℝ] E)).comp
      (ContinuousLinearMap.snd ℝ X (Space P E))) JetPoly.var
  have hx : JetPoly F π (fun z => z.2.1.1 - q z.1) :=
    (JetPoly.linear ((ContinuousLinearMap.fst ℝ P E).comp π) .var).sub
      (JetPoly.linear (q.comp (ContinuousLinearMap.fst ℝ X (Space P E))) .var)
  exact (hx.pair (.leaf Jet.base)).pair ((hB.clmComp (poly_ds.pull π)).sub (.const _))

include L in
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
theorem residual_lift {v : X} (hv : q v ∈ U) : residual F q (v,lift F s (q v)) = 0 := by
  have hi := Ring.inverse_mul_cancel _ (L.regular _ hv)
  change (Ring.inverse (ds F (q v,s (q v)))).comp (ds F (q v,s (q v))) =
    ContinuousLinearMap.id ℝ E at hi
  simp [residual,lift,hi,L.solves _ hv]

include L in
omit [FiniteDimensional ℝ X] in
theorem residual_unique {v : X} (hv : q v ∈ U) :
    ∀ᶠ w in 𝓝 (v,lift F s (q v)), residual F q w = 0 →
      q w.1 ∈ U ∧ w.2 = lift F s (q w.1) := by
  have ha : ContinuousAt (fun w : Ambient X P E => w.2.1) (v,lift F s (q v)) := by fun_prop
  filter_upwards [ha.eventually (L.local_unique hv)] with w hw he
  obtain ⟨x,⟨a,b⟩,Q⟩ := w
  have h₁ : a = q x := sub_eq_zero.mp (congrArg (fun y => y.1.1) he)
  have h₂ : F (a,b) = 0 := congrArg (fun y => y.1.2) he
  have h₃ : Q * ds F (a,b) = 1 := sub_eq_zero.mp (congrArg Prod.snd he)
  have hb : s a = b := hw.2 h₂
  subst b
  subst a
  refine ⟨hw.1,Prod.ext rfl ?_⟩
  have hi := Ring.mul_inverse_cancel _ (L.regular _ hw.1)
  change Q = Ring.inverse (ds F (q x,s (q x)))
  calc
    Q = Q * (ds F (q x,s (q x)) * Ring.inverse (ds F (q x,s (q x)))) := by rw [hi,mul_one]
    _ = _ := by rw [← mul_assoc,h₃,one_mul]

end Hilbert16.Sheet

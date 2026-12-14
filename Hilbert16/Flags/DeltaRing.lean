module

public import Hilbert16.Flags.StationaryRules

@[expose] public section

/-! Recovering full jet membership from a triangular system.
A free coordinate need not be a member of the ring itself. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.GermRing
open Scales
variable {B : Box} {R : B.GermRing} {k : ℕ} {f g : B.Scalar}

def complete (R : B.GermRing) : B.GermRing where
  ring := R.full
  constants c k := Layer.constants _ k c
  germ := GermRing.congr

lemma Operates.complete (h : R.Operates) : R.complete.Operates :=
  fun hf ht hs => operation h hf ht hs

lemma Layer.smul (h : R.Layer k f) (c : ℝ) : R.Layer k (c • f) :=
  (Layer.constants R k c).mul h

structure Delta (R : B.GermRing) (k : ℕ) (f : B.Scalar) : Prop where
  analytic : ∀ᶠ q in B.nearby, AnalyticAt ℝ f q
  regular : ∀ v, R.Layer k (diff f v)

namespace Delta

theorem congr (hf : R.Delta k f) (he : f =ᶠ[B.nearby] g) : R.Delta k g := by
  have he' : ∀ᶠ q in B.ranges, f =ᶠ[𝓝 q] g := eventually_bind.mp he
  constructor
  · apply eventually_bind.mpr
    filter_upwards [hf.analytic.filter_mono B.ranges_le_nearby,he'] with q hq ha
    exact (hq.congr ha).eventually_analyticAt
  intro v
  refine (hf.regular v).congr (eventually_bind.mpr ?_)
  filter_upwards [he'] with q hq
  exact (hq.fderiv (𝕜 := ℝ)).mono (fun t ht => congrArg (fun d => d v) ht)

theorem affine (R : B.GermRing) (k : ℕ) (L : B.X × B.Y →L[ℝ] ℝ) (c : ℝ) :
    R.Delta k (fun q => L q + c) where
  analytic := .of_forall fun q => (L.analyticAt q).add analyticAt_const
  regular v := (Layer.constants R k (L v)).congr (.of_forall fun q => by
    simp [diff])

theorem smul (hf : R.Delta k f) (c : ℝ) : R.Delta k (c • f) where
  analytic := hf.analytic.mono fun _ ha => ha.const_smul
  regular v := ((hf.regular v).smul c).congr (hf.analytic.mono fun _ ha => by
    simp only [Pi.smul_apply,diff,fderiv_const_smul ha.differentiableAt,smul_apply])

theorem add (hf : R.Delta k f) (hg : R.Delta k g) : R.Delta k (f+g) where
  analytic := (hf.analytic.and hg.analytic).mono fun _ h => h.1.add h.2
  regular v := ((hf.regular v).add (hg.regular v)).congr ((hf.analytic.and hg.analytic).mono fun _ h => by
    simp only [Pi.add_apply,diff,fderiv_add h.1.differentiableAt h.2.differentiableAt,add_apply])

theorem sum {I : Type*} {F : I → B.Scalar} (s : Finset I)
    (h : ∀ i ∈ s, R.Delta k (F i)) : R.Delta k (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hh := affine R k 0 0
    simpa only [zero_apply,add_zero,Finset.sum_empty,Pi.zero_def] using hh
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem exp (hf : R.Delta k f) (hr : R.Layer k (Real.exp ∘ f)) :
    R.Delta k (Real.exp ∘ f) where
  analytic := hf.analytic.mono fun _ h => h.rexp
  regular v := (hr.mul (hf.regular v)).congr (hf.analytic.mono fun _ h => by
    simp only [comp_def,Pi.mul_apply,diff,fderiv_exp h.differentiableAt,smul_apply,smul_eq_mul])

end Delta

lemma delta (h : f ∈ R.full) (k : ℕ) : R.Delta k f :=
  ⟨analytic h,fun v => partials h v k⟩

end Hilbert16.Elimination.Box.GermRing



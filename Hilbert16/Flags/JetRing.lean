module

public import Hilbert16.Flags.GraphDerivative

@[expose] public section

/-! The largest subring of analytic germs with every directional
partial still in a given ring of scalar germs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box
open Scales

structure GermRing (B : Box) where
  ring : Subring B.Scalar
  germ : ∀ {f g}, f ∈ ring → f =ᶠ[B.nearby] g → g ∈ ring
  constants : ∀ c : ℝ, (fun _ => c) ∈ ring

namespace GermRing
variable {B : Box} (R : B.GermRing) {f g : B.Scalar}

def Layer : ℕ → B.Scalar → Prop
  | 0,f => f ∈ R.ring ∧ ∀ᶠ x in B.nearby, AnalyticAt ℝ f x
  | k+1,f => Layer k f ∧ ∀ v, Layer k (diff f v)

variable {R} {k : ℕ}
namespace Layer

lemma base (h : R.Layer k f) : R.Layer 0 f := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.1

lemma congr (h : R.Layer k f) (he : f =ᶠ[B.nearby] g) : R.Layer k g := by
  induction k generalizing f g with
  | zero =>
    refine ⟨R.germ h.1 he,eventually_bind.mpr ?_⟩
    filter_upwards [h.2.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with q hq ha
    exact (hq.congr ha).eventually_analyticAt
  | succ k ih =>
    refine ⟨ih h.1 he,fun v => ih (h.2 v) (eventually_bind.mpr ?_)⟩
    filter_upwards [eventually_bind.mp he] with q hq
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hq).mono fun _ ht => congrArg (fun d => d v) ht

lemma constants (R : B.GermRing) (k : ℕ) (c : ℝ) : R.Layer k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact ⟨R.constants c,.of_forall fun _ => analyticAt_const⟩
  | succ _ ih => exact ⟨ih c,fun v => (ih 0).congr (.of_forall fun _ => by simp [diff])⟩

lemma neg (hf : R.Layer k f) : R.Layer k (-f) := by
  induction k generalizing f with
  | zero => exact ⟨R.ring.neg_mem hf.1,hf.2.mono fun _ h => h.neg⟩
  | succ k ih =>
    refine ⟨ih hf.1,fun v => (ih (hf.2 v)).congr ?_⟩
    filter_upwards [hf.base.2] with x hx
    simp only [diff,Pi.neg_apply,fderiv_neg,neg_apply]

lemma add (hf : R.Layer k f) (hg : R.Layer k g) : R.Layer k (f+g) := by
  induction k generalizing f g with
  | zero => exact ⟨R.ring.add_mem hf.1 hg.1,(hf.2.and hg.2).mono fun _ h => h.1.add h.2⟩
  | succ k ih =>
    refine ⟨ih hf.1 hg.1,fun v => (ih (hf.2 v) (hg.2 v)).congr ?_⟩
    filter_upwards [hf.base.2,hg.base.2] with x hx hy
    simp only [diff,Pi.add_apply,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]

lemma mul (hf : R.Layer k f) (hg : R.Layer k g) : R.Layer k (f*g) := by
  induction k generalizing f g with
  | zero => exact ⟨R.ring.mul_mem hf.1 hg.1,(hf.2.and hg.2).mono fun _ h => h.1.mul h.2⟩
  | succ k ih =>
    refine ⟨ih hf.1 hg.1,fun v => ((ih hf.1 (hg.2 v)).add (ih hg.1 (hf.2 v))).congr ?_⟩
    filter_upwards [hf.base.2,hg.base.2] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,diff,fderiv_mul hx.differentiableAt hy.differentiableAt,
      add_apply,smul_apply,smul_eq_mul]

lemma sum {I : Type*} (s : Finset I) {F : I → B.Scalar} (h : ∀ i ∈ s, R.Layer k (F i)) :
    R.Layer k (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => exact constants _ _ 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Layer

def full (R : B.GermRing) : Subring B.Scalar where
  carrier := {f | ∀ k, R.Layer k f}
  zero_mem' k := Layer.constants _ k 0
  one_mem' k := Layer.constants _ k 1
  add_mem' h g k := (h k).add (g k)
  neg_mem' h k := (h k).neg
  mul_mem' h g k := (h k).mul (g k)

lemma mem (h : f ∈ R.full) : f ∈ R.ring := (h 0).1
lemma analytic (h : f ∈ R.full) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := (h 0).2
lemma congr (h : f ∈ R.full) (he : f =ᶠ[B.nearby] g) : g ∈ R.full := fun k => (h k).congr he
lemma partials (h : f ∈ R.full) (v) : diff f v ∈ R.full := fun k => (h (k+1)).2 v

theorem closed {P : B.Scalar → Prop} (hm : ∀ f, P f → f ∈ R.ring)
    (ha : ∀ f, P f → ∀ᶠ x in B.nearby, AnalyticAt ℝ f x)
    (hd : ∀ f, P f → ∀ v, P (diff f v)) (hf : P f) : f ∈ R.full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨hm f hf,ha f hf⟩
  | succ k ih => exact ⟨ih hf,fun v => ih (hd f hf v)⟩

end GermRing
end Hilbert16.Elimination.Box


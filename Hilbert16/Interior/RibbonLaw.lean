module

public import Hilbert16.Interior.Ribbon

@[expose] public section

/-!
# Local algebraic data over a common scalar base

The algebraic condition is required on a whole ribbon.
This allows the branch preparation to respect differentiation
and later restriction to smaller ribbons.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base

variable {α X : Type} (U : Generic α)
abbrev ScalarAt (α : Type) := Line α → ℂ
def source (F : Setting α X) (x : X) : Line α := (F.parameter x,F.variableAt x)
def law (s : Set (Line α)) (f : ScalarAt α) :=
  ∀ {X : Type} (F : Setting α X), (∀ᶠ x in F.filter, source F x ∈ s) → f ∘ source F ∈ ring F

structure Controlled (f : ScalarAt α) : Prop where
  analytic : ∀ᶠ z in U.base, AnalyticAt ℝ (fun t => f (z.1,t)) z.2
  algebraic : ∃ s ∈ U.base, law s f

namespace Controlled

variable {U} {f g : ScalarAt α}

theorem congr (h : Controlled U f) (he : f =ᶠ[U.base] g) : Controlled U g := by
  constructor
  · filter_upwards [h.analytic,U.near he] with z h he
    exact h.congr he
  obtain ⟨s,hs,hh⟩ := h.algebraic
  refine ⟨_,inter_mem hs he,fun {_} F h => congr_mem (hh F (h.mono fun _ h => h.1)) ?_⟩
  exact h.mono fun _ h => h.2

theorem parameter (U : Generic α) (c : α → ℂ) : Controlled U (fun z => c z.1) :=
  ⟨.of_forall fun z => show AnalyticAt ℝ (fun _ : ℝ => c z.1) z.2 from analyticAt_const,univ,univ_mem,fun {_} F _ => parameter_mem F c⟩

theorem const (U : Generic α) (c : ℂ) : Controlled U (fun _ => c) := parameter U (fun _ => c)

theorem basepoint (U : Generic α) : Controlled U (fun z => (z.2:ℂ)) :=
  ⟨.of_forall fun _ => Complex.ofRealCLM.analyticAt _,univ,univ_mem,fun {_} F _ => variable_mem F⟩

theorem add (h : Controlled U f) (k : Controlled U g) : Controlled U (f+g) := by
  obtain ⟨s,hs,hh⟩ := h.algebraic
  obtain ⟨t,ht,kk⟩ := k.algebraic
  exact ⟨(h.analytic.and k.analytic).mono fun _ h => h.1.add h.2,s ∩ t,inter_mem hs ht,
    fun {_} F he => (ring F).add_mem (hh F (he.mono fun _ h => h.1)) (kk F (he.mono fun _ h => h.2))⟩

theorem neg (h : Controlled U f) : Controlled U (-f) := by
  obtain ⟨s,hs,hh⟩ := h.algebraic
  exact ⟨h.analytic.mono fun _ h => h.neg,s,hs,fun {_} F he => (ring F).neg_mem (hh F he)⟩

theorem sub (h : Controlled U f) (k : Controlled U g) : Controlled U (f-g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Controlled U f) (k : Controlled U g) : Controlled U (f*g) := by
  obtain ⟨s,hs,hh⟩ := h.algebraic
  obtain ⟨t,ht,kk⟩ := k.algebraic
  exact ⟨(h.analytic.and k.analytic).mono fun _ h => h.1.mul h.2,s ∩ t,inter_mem hs ht,
    fun {_} F he => (ring F).mul_mem (hh F (he.mono fun _ h => h.1)) (kk F (he.mono fun _ h => h.2))⟩

theorem pow (h : Controlled U f) (n : ℕ) : Controlled U (f^n) := by
  obtain ⟨s,hs,hh⟩ := h.algebraic
  exact ⟨h.analytic.mono fun _ h => h.pow n,s,hs,fun {_} F he => (ring F).pow_mem (hh F he) n⟩

theorem sum {ι : Type} {f : ι → ScalarAt α} (s : Finset ι) (h : ∀ i, Controlled U (f i)) :
    Controlled U (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (show Controlled U 0 from const U 0)
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem real (h : Controlled U f) : Controlled U (fun z => ((f z).re:ℂ)) := by
  obtain ⟨s,hs,hh⟩ := h.algebraic
  exact ⟨h.analytic.mono fun _ h => (Complex.ofRealCLM.analyticAt _).comp ((Complex.reCLM.analyticAt _).comp h),
    s,hs,fun {_} F he => real_mem (hh F he)⟩

variable {ι : Type} [Fintype ι]

theorem common {f : ι → ScalarAt α} (h : ∀ i, Controlled U (f i)) :
    ∃ s ∈ U.base, ∀ i, law s (f i) := by
  choose s hs hf using fun i => (h i).algebraic
  refine ⟨{z | ∀ i, z ∈ s i},eventually_all.mpr hs,fun i {_} F he => hf i F ?_⟩
  exact he.mono fun _ h => h i

theorem relations {f : ι → ScalarAt α} (h : ∀ i, Controlled U (f i)) :
    ∃ I : Ribbon U, (∀ p, AnalyticOnNhd ℝ (fun x i => f i (p,x)) (I.area p)) ∧
      Poles.AlgebraicData (fun p x y => x ∈ I.area p ∧ ∀ i, y i = f i (p,x)) := by
  obtain ⟨s,hs,hf⟩ := common h
  have ha := eventually_all.mpr fun i => (h i).analytic
  obtain ⟨I,hI⟩ := U.ribbon (ha.and hs)
  refine ⟨I,fun p x hx => AnalyticAt.pi (hI p x hx).1,fun {_} F _ he i => ?_⟩
  have hg := hf i F (he.mono fun _ h => (hI _ _ h.1).2)
  exact congr_mem hg (he.mono fun _ h => (h.2 i).symm)

end Controlled
end Hilbert16.Interior.Scene

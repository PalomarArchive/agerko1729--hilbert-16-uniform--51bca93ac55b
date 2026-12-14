module

public import Hilbert16.Interior.ControlBranch

@[expose] public section

/-!
# Algebraic root selection in an open base ribbon

Roots may first be chosen on the physical points of a
generic ultrafilter. An analytic branch on whole base
intervals realizes the same root eventually.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Controlled
open Base Scalar Poles

variable {α : Type} {U : Generic α} {m : ℕ} {a : Line α → Coeff m}
  (ha : ∀ i, Controlled U (fun z => a z i))
include ha

theorem root {f : ScalarAt α}
    (hf : ∀ᶠ z in U.base, AnalyticAt ℝ (fun t => f (z.1,t)) z.2)
    (hn : ∀ᶠ z in U.base, a z ≠ 0) (he : ∀ᶠ z in U.base, poly (a z) (f z) = 0) : Controlled U f := by
  obtain ⟨s,hs,h⟩ := common ha
  refine ⟨hf,_,inter_mem hs (hn.and he),fun {_} F hF => ?_⟩
  exact roots_mem (a := a ∘ source F) (fun i => h i F (hF.mono fun _ h => h.1))
    (hF.mono fun _ h => h.2.1) (hF.mono fun _ h => h.2.2)

theorem lift_active (hn : ∀ᶠ z in U.line, a z ≠ 0) : ∀ᶠ z in U.base, a z ≠ 0 := by
  have h : ∀ᶠ z in U.line, ∃ i, a z i ≠ 0 := hn.mono fun _ h => by
    by_contra! he
    exact h (funext he)
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact ((ha i).lift_ne hi).mono fun _ h he => h (congrFun he i)

theorem motion (hn : ∀ᶠ z in U.base, a z ≠ 0) :
    ∃ (I : Ribbon U) (b : Line α → Coeff m) (k : Fin (m+1)),
      ∀ p, Motion (fun x => a (p,x)) (fun x => b (p,x)) k (I.area p) := by
  classical
  obtain ⟨I,hI,hR⟩ := relations ha
  let R := fun p x (y : Coeff m) => x ∈ I.area p ∧ ∀ i, y i = a (p,x) i
  obtain ⟨n,h⟩ := branches (R := R) (fun {_} F z => hR F z)
  choose S hS hM using h
  obtain ⟨J,hJ⟩ := U.ribbon ((U.base_of (q := fun z => z ∈ I.set) I fun _ _ h => h).and ((U.avoiding S hS).and hn))
  have H (p) : ∃ b k, Motion (fun x => a (p,x)) b k (J.area p) := by
    rcases hM p (J.area p) (fun x => a (p,x)) (J.open' p) (J.connected p)
      (fun x hx => (hJ _ _ hx).2.1) (fun x hx => hI _ _ (hJ _ _ hx).1)
      (fun x hx => ⟨(hJ _ _ hx).1,fun _ => rfl⟩) with hv|hb
    · have he : J.area p = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => (hJ _ _ hx).2.2 (hv _ hx)
      rw [he]
      exact ⟨0,0,fun _ h => h.elim,fun _ h => h.elim,fun _ _ _ h => h.elim⟩
    exact hb
  choose b k hb using H
  have he : ∀ᶠ (z : Line α) in U.line, ∃ i, k z.1 = i := .of_forall fun _ => ⟨_,rfl⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp he
  let K := J.restrict (fun p => k p = i) hi
  refine ⟨K,fun z => b z.1 z.2,i,fun p => ?_⟩
  by_cases he : k p = i
  · simpa [K,Ribbon.restrict,he] using hb p
  have hE : K.area p = ∅ := by simp [K,Ribbon.restrict,he]
  rw [hE]
  exact ⟨fun _ h => h.elim,fun _ h => h.elim,fun _ _ _ h => h.elim⟩

theorem select_root {z : Point α → ℂ} (hn : ∀ᶠ x in U.line, a x ≠ 0)
    (hz : ∀ᶠ x in U.filter, poly (a (project x)) (z x) = 0) :
    ∃ f : ScalarAt α, Controlled U f ∧ (∀ᶠ x in U.base, poly (a x) (f x) = 0) ∧
      ∀ᶠ x in U.filter, f (project x) = z x := by
  obtain ⟨I,b,k,hb⟩ := motion ha (lift_active ha hn)
  have he : ∀ᶠ x in U.filter, ∃ j : Fin k.val, b (project x) (index k j) = z x := by
    filter_upwards [show ∀ᶠ (x : Point α) in U.filter, x.2.1 ∈ I.area x.1 from I.physical,hz] with x hx hz
    have hh : ListAt (a (project x)) (b (project x)) k := (hb x.1).factor _ hx
    rw [hh.factor,mul_eq_zero] at hz
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp (hz.resolve_left hh.nonzero)
    exact ⟨i,(sub_eq_zero.mp hi).symm⟩
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp he
  let f := fun x => b x (index k j)
  have hf : ∀ᶠ x in U.base, poly (a x) (f x) = 0 :=
    U.base_of I fun p x hx => ((hb p).factor _ hx).root j.isLt
  refine ⟨f,root ha ?_ (lift_active ha hn) hf,hf,hj⟩
  exact U.base_of I fun p x hx => analytic_project ((hb p).analytic _ hx) _

end Hilbert16.Interior.Scene.Controlled

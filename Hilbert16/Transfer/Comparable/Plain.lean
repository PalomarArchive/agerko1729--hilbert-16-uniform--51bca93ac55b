module

public import Hilbert16.Transfer.Comparable.Catalogue

@[expose] public section

/-! Centered expressions and their analytic compositions. -/

noncomputable section
namespace Hilbert16.Transfer
open Flags Flags.Layout Generated Set Filter Topology
variable {n : ℕ} {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [Fintype I] {J : Set Y} {V : Set (Point n Y)} {i : Fin (n+1)}

namespace Catalogue.Plain
variable {C : Catalogue i I} {F G : Point n Y → ℂ} {a b : Y → ℂ}

lemma congr (h : C.Plain J V F a) (he : ∀ x ∈ V, F x = G x) (hc : ∀ y, a y = b y) :
    C.Plain J V G b := by
  obtain ⟨H,hH,ha,hf⟩ := h
  exact ⟨H,hH,fun y => (ha y).trans (hc y),fun x hx => (he _ hx).symm.trans (hf _ hx)⟩

lemma ord (h : AnalyticOnNhd ℂ a J) : C.Plain J V (fun x => a x.2) a :=
  ⟨fun x => a x.1,fun _ hy => (h _ hy).comp_of_eq analyticAt_fst rfl,fun _ => rfl,fun _ _ => rfl⟩

lemma const (t : ℂ) : C.Plain J V (fun _ => t) (fun _ => t) :=
  ord (a := fun _ => t) (fun _ _ => analyticAt_const)

lemma coord (u : I) : C.Plain J V (word i (C.step u)) (fun _ => 0) :=
  ⟨fun x => x.2 u,fun _ _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) u).analyticAt _).comp analyticAt_snd,
    fun _ => rfl,fun _ _ => rfl⟩

lemma add (h : C.Plain J V F a) (h' : C.Plain J V G b) :
    C.Plain J V (fun x => F x + G x) (fun y => a y + b y) := by
  obtain ⟨H,hH,ha,hf⟩ := h
  obtain ⟨K,hK,hb,hg⟩ := h'
  exact ⟨fun z => H z + K z,fun _ hy => (hH _ hy).add (hK _ hy),
    fun y => congrArg₂ (· + ·) (ha y) (hb y),fun x hx => congrArg₂ (· + ·) (hf _ hx) (hg _ hx)⟩

lemma mul (h : C.Plain J V F a) (h' : C.Plain J V G b) :
    C.Plain J V (fun x => F x * G x) (fun y => a y * b y) := by
  obtain ⟨H,hH,ha,hf⟩ := h
  obtain ⟨K,hK,hb,hg⟩ := h'
  exact ⟨fun z => H z * K z,fun _ hy => (hH _ hy).mul (hK _ hy),
    fun y => congrArg₂ (· * ·) (ha y) (hb y),fun x hx => congrArg₂ (· * ·) (hf _ hx) (hg _ hx)⟩

lemma inv (h : C.Plain J V F a) (hz : ∀ y ∈ J, a y ≠ 0) :
    C.Plain J V (fun x => (F x)⁻¹) (fun y => (a y)⁻¹) := by
  obtain ⟨H,hH,ha,hf⟩ := h
  exact ⟨fun z => (H z)⁻¹,fun _ hy => (hH _ hy).inv ((ha _).trans_ne (hz _ hy)),
    fun y => congrArg _ (ha y),fun x hx => congrArg _ (hf _ hx)⟩

lemma comp {u : ℂ × Y → ℂ} (h : C.Plain J V F a) (hu : ∀ y ∈ J, AnalyticAt ℂ u (a y,y)) :
    C.Plain J V (fun x => u (F x,x.2)) (fun y => u (a y,y)) := by
  obtain ⟨H,hH,ha,hf⟩ := h
  refine ⟨fun z => u (H z,z.1),fun _ hy =>
    (hu _ hy).comp_of_eq ((hH _ hy).prod analyticAt_fst) (Prod.ext (ha _) rfl),?_,?_⟩
  · exact fun y => congrArg (fun v => u (v,y)) (ha y)
  exact fun x hx => congrArg (fun v => u (v,x.2)) (hf _ hx)

lemma sum {κ : Type*} {s : Finset κ} {D : κ → Point n Y → ℂ}
    (h : ∀ k ∈ s, C.Plain J V (D k) (fun _ => 0)) :
    C.Plain J V (fun x => ∑ k ∈ s, D k x) (fun _ => 0) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (C := C) (J := J) (V := V) 0
  | @insert u s hu ih =>
    simp only [Finset.sum_insert hu]
    simpa only [add_zero] using (h u (by simp)).add (ih fun k hk => h _ (by simp [hk]))

end Catalogue.Plain
end Hilbert16.Transfer


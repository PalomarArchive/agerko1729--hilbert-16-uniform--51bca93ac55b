module

public import Hilbert16.Interior.LinkExponential

@[expose] public section

/-! # Analytic operations with known finite centers at a displaced flag -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Flags Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def Tracked (f : Env C X → ℝ) (b : ℝ) :=
  ∃ F : FramePoint C X → ℂ, ∃ g : Ordinary C X → ℂ, C.layout.UniformAction (center C X) F g ∧
    g (center C X) = b ∧ ∀ᶠ u in near C X, F (eval C u.1 u.2) = f u

namespace Tracked
variable {f g : Env C X → ℝ} {a b : ℝ}

theorem const (a : ℝ) : Tracked (C := C) (X := X) (fun _ => a) a :=
  ⟨_,_,Layout.UniformAction.ordinary (g := fun _ => (a:ℂ)) analyticAt_const,rfl,.of_forall fun _ => rfl⟩

theorem congr (h : Tracked f b) (he : f =ᶠ[near C X] g) : Tracked g b := by
  obtain ⟨F,G,h,hG,hF⟩ := h
  exact ⟨F,G,h,hG,(hF.and he).mono fun _ h => h.1.trans (congrArg Complex.ofReal h.2)⟩

theorem step {q : (Fin n → ℝ) →L[ℝ] X} {s : X → ℝ} (h : Tracked (s ∘ arg C q) a) : Step C q s := by
  obtain ⟨F,G,h,_,hF⟩ := h
  exact ⟨F,G,h,hF⟩

theorem add (h : Tracked f a) (k : Tracked g b) : Tracked (f+g) (a+b) := by
  obtain ⟨F,G,h,hG,hF⟩ := h
  obtain ⟨H,K,k,hK,hH⟩ := k
  refine ⟨F+H,G+K,h.add k,(congrArg₂ (·+·) hG hK).trans (Complex.ofReal_add _ _).symm,?_⟩
  filter_upwards [hF,hH] with x hf hh
  exact (congrArg₂ (·+·) hf hh).trans (Complex.ofReal_add _ _).symm

theorem mul (h : Tracked f a) (k : Tracked g b) : Tracked (f*g) (a*b) := by
  obtain ⟨F,G,h,hG,hF⟩ := h
  obtain ⟨H,K,k,hK,hH⟩ := k
  let V := fun x (i : Bool) => if i then H x else F x
  let W := fun x (i : Bool) => if i then K x else G x
  have hv : ∀ i, C.layout.UniformAction (center C X) (fun x => V x i) (fun x => W x i) := by
    rintro (_|_)
    · exact h
    exact k
  have ht : C.layout.UniformAction (center C X) (F*H) (G*K) :=
    Layout.UniformAction.operation (u := fun x => x false*x true) hv
      ((analyticAt_pi_iff.mp analyticAt_id false).mul (analyticAt_pi_iff.mp analyticAt_id true))
  refine ⟨_,_,ht,by simp only [Pi.mul_apply,hG,hK,Complex.ofReal_mul],?_⟩
  filter_upwards [hF,hH] with x hf hh
  simp only [Pi.mul_apply,hf,hh,Complex.ofReal_mul]

theorem inv (h : Tracked f a) (ha : a ≠ 0) : Tracked f⁻¹ a⁻¹ := by
  obtain ⟨F,G,h,hG,hF⟩ := h
  have hn : G (center C X) ≠ 0 := by rw [hG]; exact_mod_cast ha
  have hi : C.layout.UniformAction (center C X) F⁻¹ G⁻¹ :=
    pair_value (k := id) (U := fun p => p.2⁻¹) h analyticAt_id (analyticAt_snd.inv hn)
  refine ⟨F⁻¹,G⁻¹,hi,(congrArg Inv.inv hG).trans (Complex.ofReal_inv _).symm,?_⟩
  filter_upwards [hF] with x hf
  exact (congrArg Inv.inv hf).trans (Complex.ofReal_inv _).symm

theorem sum {I : Type} (s : Finset I) {f : I → Env C X → ℝ}
    (h : ∀ i ∈ s, Tracked (f i) 0) : Tracked (∑ i ∈ s, f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa only [zero_add] using (h _ (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

end Tracked
end Hilbert16.Interior.Links

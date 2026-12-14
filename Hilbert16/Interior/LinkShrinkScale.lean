module

public import Hilbert16.Interior.LinkTracked

@[expose] public section

/-! # Reciprocals and ordered quotients of dependent scales -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Flags Elimination Insertion
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem eval_tags (i) (w : Env C X) :
    tags C X i (eval C w.1 w.2).2 = C.layout.background i (C.back w.1) := by
  rw [point]
  have h := (System.start C).bg_value i (C.back w.1)
  change (System.start C).bg i (C.coords (C.back w.1)).2 = _ at h
  rw [C.coords_back] at h
  exact ((System.start C).complexBG_eq i w.1.2).trans (congrArg Complex.ofReal h)

namespace Tracked
variable {c : Fin (C.n+1) → ℝ} {i j : Fin (C.n+1)}

theorem decay {k : Fin (C.n+1)} (h : Layout.Head c k) {b : Ordinary C X → ℂ}
    (hb : AnalyticAt ℂ b (center C X)) {a : Env C X → ℝ}
    (ha : ∀ w, b (eval C w.1 w.2).2 = a w) :
    Tracked (fun w => Real.exp (-(∑ i,c i*C.scales i w.1)+a w)) 0 := by
  let e := Layout.exponent (Fin.last C.n) c
  have hh : C.layout.UniformAction (center C X) (Layout.powerFn e) 0 :=
    Layout.UniformAction.power (Layout.exponent_pos (Fin.le_last _) h)
  have hu : C.layout.UniformAction (center C X)
      (fun x => Layout.powerFn e x * Complex.exp (b x.2)) (fun t => 0 * Complex.exp (b t)) :=
    pair_value (U := fun p => p.2 * Complex.exp p.1) hh hb (analyticAt_snd.mul analyticAt_fst.cexp)
  refine ⟨_,_,hu,by simp,Eventually.of_forall fun w => ?_⟩
  have he : ∑ i : Fin (C.n+1), c i.rev • (↑(C.scales i.rev w.1):ℂ) = ↑(∑ i,c i*C.scales i w.1) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_bij (fun i _ => i.rev) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i _ j _ h
      simpa using congrArg Fin.rev h
    · exact fun i _ => ⟨i.rev,Finset.mem_univ _,Fin.rev_rev _⟩
    intro i _; rw [Complex.real_smul,Complex.ofReal_mul]
  rw [ha,point]
  change Complex.exp (-∑ i : Fin (C.n+1),c i.rev • (↑(C.scales i.rev w.1):ℂ)) * _ = _
  rw [he,← Complex.exp_add,Complex.ofReal_exp,Complex.ofReal_add,Complex.ofReal_neg]

theorem inverse_scale (hi : C.layout.dep i) : Tracked (fun w : Env C X => (C.scales i w.1)⁻¹) 0 := by
  have he : Layout.Head (C.layout.coeff i) (C.layout.child i) :=
    ⟨C.layout.coeff_pos hi,fun _ h => by_contra fun hn => h.not_ge (C.layout.coeff_le_child hn)⟩
  have ht := decay he (analytic_tags i (center C X)).neg (a := fun w => -C.layout.background i (C.back w.1))
    (fun w => (congrArg Neg.neg (eval_tags i w)).trans (Complex.ofReal_neg _).symm)
  refine ht.congr (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [C.scales_dep hi,← Real.exp_neg,neg_add]

theorem smaller_scale (hi : C.layout.dep i) (hj : C.layout.dep j) (hl : j < i) :
    Tracked (fun w : Env C X => C.scales j w.1/C.scales i w.1) 0 := by
  obtain ⟨k,_,hp,hh⟩ := C.layout.positive_difference hi hj hl
  have he : Layout.Head (C.layout.coeff i-C.layout.coeff j) k :=
    ⟨sub_pos.mpr hp,fun _ h => sub_eq_zero.mpr (hh _ h).symm⟩
  have ht := decay he ((analytic_tags j (center C X)).sub (analytic_tags i _))
    (a := fun w => C.layout.background j (C.back w.1)-C.layout.background i (C.back w.1))
    (fun w => (congrArg₂ (·-·) (eval_tags j w) (eval_tags i w)).trans (Complex.ofReal_sub _ _).symm)
  refine ht.congr (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [C.scales_dep hi,C.scales_dep hj,← Real.exp_sub]
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  congr 1
  ring

end Tracked
end Hilbert16.Interior.Links

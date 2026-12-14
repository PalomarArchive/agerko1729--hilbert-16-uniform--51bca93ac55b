module

public import Hilbert16.Interior.LinkSteps
public import Hilbert16.Interior.LinkPieces

@[expose] public section

/-! # Transmissions between cuts as positive flag monomials -/

noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Interior.Links
open Flags Flags.Layout Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {q : (Fin n → ℝ) →L[ℝ] X} {f : C.box.Scalar} (H : Bridge.Clock C f)

def exponent := Layout.exponent (Fin.last C.n) (fun i => if i ≤ H.r then H.a i else 0)

theorem exponent_positive : 0 < exponent H := by
  refine Layout.exponent_pos (Fin.le_last H.r) ⟨?_,?_⟩
  · simpa using H.pos
  intro j hj
  simp [hj.not_ge]

theorem power_eq (x : FramePoint C X) : powerFn (exponent H) x =
    Complex.exp (-(H.a H.r*x.1 H.r + ∑ i ∈ Finset.Iio H.r,(H.a i:ℂ)*x.1 i)) := by
  classical
  let a := fun i => if i ≤ H.r then H.a i else 0
  have he : ∑ i : Fin (C.n+1), a i.rev • x.1 i.rev = ∑ i, (a i:ℂ)*x.1 i := by
    refine Finset.sum_bij (fun i _ => i.rev) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => Complex.real_smul)
    · intro i _ j _ h
      simpa using congrArg Fin.rev h
    exact fun i _ => ⟨i.rev,Finset.mem_univ _,Fin.rev_rev _⟩
  have ht : ∑ i, (a i:ℂ)*x.1 i = ∑ i ∈ insert H.r (Finset.Iio H.r),(H.a i:ℂ)*x.1 i := by
    calc
      _ = ∑ i ∈ insert H.r (Finset.Iio H.r),(a i:ℂ)*x.1 i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hv : ¬ i ≤ H.r := fun h => hi (Finset.mem_insert.mpr (h.eq_or_lt.imp_right Finset.mem_Iio.mpr))
        simp [a,hv]
      _ = _ := Finset.sum_congr rfl fun i hi => by
        have h : i ≤ H.r := (Finset.mem_insert.mp hi).elim Eq.le (fun h => (Finset.mem_Iio.mp h).le)
        rw [show a i = H.a i from ite_eq_left h]
  change Complex.exp (-∑ i : Fin (C.n+1), a i.rev • x.1 i.rev) = _
  rw [he,ht,Finset.sum_insert (by simp)]

theorem exponential (v : X →L[ℝ] ℝ) (H : Bridge.Clock C (v ∘ q ∘ C.back)) :
    Step C q (fun x => Real.exp (-v x)) := by
  let U := fun w : ℂ × ℂ => w.2 * Complex.exp (-w.1)
  have ha (w) : AnalyticAt ℂ U w := analyticAt_snd.mul analyticAt_fst.neg.cexp
  have h : C.layout.UniformAction (center C X) (powerFn (exponent H)) 0 :=
    Flags.Layout.UniformAction.power (exponent_positive H)
  refine ⟨_,_,pair_value h (analytic_extra H v _) (ha _),Eventually.of_forall fun w => ?_⟩
  let x := eval C w.1 w.2
  change powerFn (exponent H) x * Complex.exp (-extra H v x.2) = _
  rw [power_eq,← Complex.exp_add,← neg_add,add_assoc]
  change Complex.exp (-(action H v (eval C w.1 w.2))) = _
  rw [action_eq]
  simp only [arg,comp_apply,map_add,Complex.ofReal_exp,Complex.ofReal_neg]

theorem transmission (v : X →L[ℝ] ℝ) (H : Bridge.Clock C (v ∘ q ∘ C.back)) {d : ℝ} (hd : 0 ≤ d) :
    Step C q (fun x => Real.exp (-(d*v x))) := by
  rcases hd.eq_or_lt with rfl|hd
  · exact ⟨_,_,Flags.Layout.UniformAction.ordinary (g := fun _ => 1) analyticAt_const,Eventually.of_forall fun _ => by simp⟩
  exact exponential (d • v) (H.scale hd)

end Hilbert16.Interior.Links

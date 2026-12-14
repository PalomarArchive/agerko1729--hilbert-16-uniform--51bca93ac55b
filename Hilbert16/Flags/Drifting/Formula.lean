module

public import Hilbert16.Flags.Drifting.Norm
public import Hilbert16.Flags.Drifting.Smooth

@[expose] public section

/-! The recursive formula for the Wirtinger defect only involves
dependent backgrounds. Every free path is analytic away from the poles. -/

noncomputable section
open Filter Function Set Complex Topology
open scoped Classical
namespace Hilbert16.CauchyGreen

lemma dbar_fun_sum {α : Type*} {s : Finset α} {f : α → ℂ → ℂ} {z : ℂ}
    (hf : ∀ j ∈ s,DifferentiableAt ℝ (f j) z) :
    dbar (fun w => ∑ j ∈ s, f j w) z = ∑ j ∈ s, dbar (f j) z := by
  simp only [dbar,fderiv_fun_sum hf,sum_apply,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]

lemma weighted_dbar {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (c : ℂ) :
    dbar (fun w => c*exp (f w)) z = c*exp (f z)*dbar f z := by
  rw [dbar_mul (differentiableAt_const c) hf.cexp,dbar_eq_zero (differentiableAt_const c),Gluing.dbar_exp hf]
  ring

end Hilbert16.CauchyGreen

namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j k : Fin (n+1)} {z : ℂ}

lemma free_analytic (hc : ∀ j ≤ i, L.capped j → L.denominator a b j z ≠ 0) (hi : ¬ L.dep i) :
    AnalyticAt ℂ (L.path a b i) z := by
  let b' : Fin (n+1) → ℂ → ℂ := fun _ _ => 0
  rw [show L.path a b i = L.path a b' i from funext fun w => L.free_path_independent _ _ _ _ hi]
  refine L.path_analytic (fun j _ _ => analyticAt_const) ?_ i le_rfl
  intro j hj hk
  rw [denominator,L.free_path_independent a b' b z (L.cap_spec hk).2.2.2]
  exact hc j hj hk

def sources (i : Fin (n+1)) := Finset.univ.filter fun j => L.coeff i j ≠ 0

lemma source_lt (hi : L.dep i) (hj : j ∈ L.sources i) : j < i :=
  (L.coeff_le_child (Finset.mem_filter.mp hj).2).trans_lt (L.child_lt hi)

lemma path_sum (hi : L.dep i) :
    L.path a b i = fun w => (∑ j ∈ L.sources i, (L.coeff i j:ℂ)*exp (L.path a b j w)) + b i w := by
  funext w
  rw [L.path_rule,rule,ite_eq_left hi]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have h : L.coeff i j = 0 := by simpa [sources] using hj
  simp [h]

lemma path_dbar_sum (hi : L.dep i) (hb : DifferentiableAt ℝ (b i) z)
    (hp : ∀ j < i, DifferentiableAt ℝ (L.path a b j) z) :
    dbar (L.path a b i) z =
      (∑ j ∈ L.sources i, (L.coeff i j:ℂ)*exp (L.path a b j z)*dbar (L.path a b j) z) + dbar (b i) z := by
  have hf j (hj : j ∈ L.sources i) : DifferentiableAt ℝ
      (fun w => (L.coeff i j:ℂ)*exp (L.path a b j w)) z :=
    (hp j (L.source_lt hi hj)).cexp.const_mul _
  rw [L.path_sum hi,Gluing.dbar_add (DifferentiableAt.fun_sum hf) hb,dbar_fun_sum hf]
  congr 1
  exact Finset.sum_congr rfl fun j hj => weighted_dbar (hp j (L.source_lt hi hj)) _

end Hilbert16.Flags.Layout

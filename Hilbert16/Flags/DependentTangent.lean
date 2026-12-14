module

public import Hilbert16.Flags.DependentPoint

@[expose] public section

/-! The triangular chain rule at an actual scale point.
Free-coordinate entries remain constant. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (v : Point n Y)

def flow (i : Fin (n+1)) (w : Point n Y) : ℂ :=
  if L.dep i then w.1 i * ((∑ j,(L.coeff i j : ℂ) * (if j < i then flow j w else 0)) +
    fderiv ℂ (bg i) w.2 v.2) else v.1 i
termination_by i.val

def lifted (w : Point n Y) : Point n Y := (fun i => L.flow bg v i w,v.2)

lemma flow_free {i : Fin (n+1)} (hi : ¬ L.dep i) (w : Point n Y) : L.flow bg v i w = v.1 i := by
  rw [flow,ite_eq_right hi]

lemma flow_dep {i : Fin (n+1)} (hi : L.dep i) (w : Point n Y) :
    L.flow bg v i w = w.1 i * ((∑ j,(L.coeff i j : ℂ) * L.flow bg v j w) + fderiv ℂ (bg i) w.2 v.2) := by
  rw [flow,ite_eq_left hi]
  refine congrArg (fun u => w.1 i * (u+fderiv ℂ (bg i) w.2 v.2)) (Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hj : L.coeff i j = 0
  · simp [hj]
  rw [ite_eq_left ((L.coeff_le_child hj).trans_lt (L.child_lt hi))]

variable {w : Point n Y} (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) w.2)
include hg

theorem regenerated_flow (i : Fin (n+1)) :
    fderiv ℂ (L.regenerated bg i) w v = L.flow bg v i (L.rebuild bg w) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hd : L.dep i
    · have hc := ((hg _ hd).differentiableAt.hasFDerivAt.comp w (hasFDerivAt_snd (𝕜 := ℂ)))
      have ht := ((HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        ((L.regenerated_analytic bg hg j).differentiableAt.hasFDerivAt.const_mul (L.coeff i j:ℂ)))).add hc).cexp
      have he := funext (L.regenerated_dep bg hd)
      rw [L.flow_dep bg v hd]
      change _ = L.regenerated bg i w * (_ + _)
      rw [he]
      have hv := DFunLike.congr_fun ht.fderiv v
      simp only [smul_apply,smul_eq_mul,add_apply,sum_apply,ContinuousLinearMap.comp_apply] at hv
      refine hv.trans ?_
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : L.coeff i j = 0
      · simp [hj]
      rw [ih _ ((L.coeff_le_child hj).trans_lt (L.child_lt hd))]
    rw [funext (L.regenerated_free bg hd),L.flow_free bg v hd]
    let p := (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ _ Y)
    exact DFunLike.congr_fun p.fderiv v

theorem rebuild_flow : fderiv ℂ (L.rebuild bg) w v = L.lifted bg v (L.rebuild bg w) := by
  have h := (hasFDerivAt_pi.mpr (fun j => (L.regenerated_analytic bg hg j).differentiableAt.hasFDerivAt)).prodMk
    (hasFDerivAt_snd (𝕜 := ℂ))
  refine (DFunLike.congr_fun h.fderiv v).trans (Prod.ext (funext fun j => ?_) rfl)
  exact L.regenerated_flow bg v hg j

omit hg in
def forced (F : Point n Y → ℂ) (z : Point n Y) := fderiv ℂ F z (L.lifted bg v z)

theorem forced_eq {F : Point n Y → ℂ} (hF : DifferentiableAt ℂ F (L.rebuild bg w)) :
    fderiv ℂ (F ∘ L.rebuild bg) w v = L.forced bg v F (L.rebuild bg w) := by
  rw [fderiv_comp w hF (L.rebuild_analytic bg hg).differentiableAt,ContinuousLinearMap.comp_apply,L.rebuild_flow bg v hg]
  rfl

end Hilbert16.Flags.Layout

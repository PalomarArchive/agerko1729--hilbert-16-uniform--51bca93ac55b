module

public import Hilbert16.Flags.Regularity
public import Hilbert16.Flags.Drifting.Background

@[expose] public section

/-! Real smoothness at pole-free points of a flag path. -/

noncomputable section
open Filter Set Complex Topology
namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n m : ℕ} (L : Layout f l n)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {B W Y : ℝ} {i : Fin (n+1)}

theorem path_smooth {s : ℂ} {p : Fin (n+1)} (hb : ∀ j ≤ p, L.dep j → ContDiffAt ℝ m (b j) s)
    (hc : ∀ j ≤ p, L.capped j → L.denominator a b j s ≠ 0) :
    ∀ i ≤ p, ContDiffAt ℝ m (L.path a b i) s := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hip
    have hprev : ∀ j < i, ContDiffAt ℝ m (L.path a b j) s := fun j h => ih j h (h.le.trans hip)
    have hs : ContDiffAt ℝ m (fun t => (L.slow i a : ℂ) * Complex.exp t) s :=
      contDiffAt_const.mul contDiffAt_id.cexp
    rw [show L.path a b i = fun t => L.rule a i (b i t) t (fun j => L.path a b j t)
      from funext (L.path_rule a b i)]
    unfold rule
    split_ifs with hd h0 hp hcap
    · refine (ContDiffAt.sum fun j _ => ?_).add (hb i hip hd)
      by_cases hz : L.coeff i j = 0
      · simp [hz, contDiffAt_const]
      · exact contDiffAt_const.mul (hprev j ((L.coeff_le_child hz).trans_lt (L.child_lt hd))).cexp
    · exact hs
    · have hk := hprev _ ((L.root_le _).trans_lt (prev_lt h0))
      exact (((analyticAt_iterate_cexp _ _).restrictScalars.contDiffAt.comp _ (hk.cexp.pow 2)).pow 2).add hs
    · have hy : ContDiffAt ℝ m (fun t => (L.eta i a : ℂ) * Complex.exp (L.path a b (L.cap i) t)) s :=
        contDiffAt_const.mul (hprev _ (L.cap_spec hcap).1).cexp
      have hv : AnalyticAt ℂ (fun z : ℂ => z⁻¹) (L.denominator a b i s) :=
        analyticAt_id.inv (hc i hip hcap)
      simp only [div_eq_mul_inv]
      exact (hprev _ (prev_lt h0)).add ((hs.mul hy).mul
        (hv.restrictScalars.contDiffAt.comp s (hs.add hy)))
    · exact (hprev _ (prev_lt h0)).add hs


theorem sideFn_smooth {s : ℂ}
    (ha : ∀ j ≤ i, ContDiffAt ℝ m (L.path a b j) s)
    (hp : 0 < (L.path a b i s).re) (A K : ℝ) :
    ContDiffAt ℝ m (L.sideFn a b i A K) s := by
  have hi := ha i le_rfl
  exact (hi.cexp.sub (contDiffAt_const.mul (ContDiffAt.sum
    (fun j hj => (ha j (Finset.mem_Iio.mp hj).le).cexp)))).sub
    ((correction_analytic hp K).restrictScalars.contDiffAt.comp s hi)

variable {L}
lemma Drifting.path_seam (h : L.Drifting a b B W Y) (ha : L.Ready a) {u : ℝ} (hu : -B-1 < u) (i) :
    AnalyticAt ℂ (L.path a b i) u := L.path_analytic_real ha u (h.real hu) (h.seam u hu) i

lemma Drifting.rate_seam (h : L.Drifting a b B W Y) (ha : L.Ready a) {u : ℝ} (hu : -B-1 < u) (i) :
    AnalyticAt ℝ (L.rate a b i) u := (analytic_re_real (h.path_seam ha hu i)).deriv

end Hilbert16.Flags.Layout

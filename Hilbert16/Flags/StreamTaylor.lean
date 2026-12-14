module

public import Hilbert16.Flags.ArcPredictor

@[expose] public section

/-! Matching a coordinate Taylor polynomial to the
independent part of the scalar predictor. -/

noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.Gaussian.Request
open DiscEstimate Complexify
variable {ι : Type} [Fintype ι] {d : ℕ} (Q : Request ι d) {φ : ℂ → ι → ℂ}

lemma taylor_poly (ha : AnalyticAt ℂ φ (Q.place.re:ℂ)) (h₀ : φ Q.place.re = lift Q.center)
    (hk : ∀ j : Fin (d+2),iteratedDeriv (j.val+1) φ (Q.place.re:ℂ) = lift (Q.jets j))
    (i : ι) : Q.taylor i = poly (fun z => φ z i) Q.place.re (d+3) Q.place := by
  have he : Q.place-(Q.place.re:ℂ) = (Q.place.im:ℂ)*Complex.I := sub_eq_iff_eq_add'.mpr (Complex.re_add_im _).symm
  let F := fun j : ℕ => (Q.place-(Q.place.re:ℂ))^j * (iteratedDeriv j (fun z => φ z i) (Q.place.re:ℂ)/(j.factorial:ℂ))
  change _ = ∑ j ∈ Finset.range (d+2+1),F j
  rw [← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  have h' : F 0 = (Q.center i:ℂ) := by simp [F,h₀,Complexify.lift]
  change _ = F 0 + _
  rw [h',taylor]
  refine congrArg (fun t => (Q.center i:ℂ)+t) (Finset.sum_congr rfl fun j _ => ?_)
  simp only [F,Fin.val_succ,he,coordinate_jet ha,hk,Complexify.lift,TrialSegment.divided,real_smul,
    ofReal_div,ofReal_pow,ofReal_natCast,mul_pow]
  ring

lemma close_bounds {r K : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hK : 0 ≤ K)
    (h₀ : φ Q.place.re = lift Q.center)
    (hk : ∀ j : Fin (d+2),iteratedDeriv (j.val+1) φ (Q.place.re:ℂ) = lift (Q.jets j))
    (hp : φ Q.place = Q.target)
    (ha : ∀ z ∈ closedBall (Q.place.re:ℂ) r,AnalyticAt ℂ φ z ∧ ‖φ z‖ ≤ K)
    (hv : |Q.place.im| ≤ r) : Q.close ((DiscEstimate.cost r)^(d+3)*K) := by
  have hz : Q.place ∈ closedBall (Q.place.re:ℂ) r := by rwa [mem_closedBall,dist_eq_norm,vertical_norm]
  have ha' := (ha _ (mem_closedBall_self hr.le)).1
  have cost' := zero_le_one.trans (cost_one hr hr')
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let e : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hh (z) (hz : z ∈ closedBall (Q.place.re:ℂ) r) : AnalyticAt ℂ (fun z => φ z i) z :=
    (e.analyticAt _).comp (ha z hz).1
  have hu : Bounds (fun z => φ z i) Q.place.re r (d+3) K := by
    refine ⟨hr,hr',hh _ (mem_closedBall_self hr.le),fun _ hz => (hh _ hz).restrictScalars.contDiffAt,
      fun _ hz => (norm_le_pi_norm _ _).trans (ha _ hz).2,?_⟩
    intro z hz
    rw [CauchyGreen.dbar_eq_zero (hh _ hz).differentiableAt,norm_zero]
    positivity
  have he := hu.remainder hz
  rw [← Q.taylor_poly ha' h₀ hk i,vertical_norm,mul_comm] at he
  rw [Pi.sub_apply,← hp];exact he

end Hilbert16.Flags.Gaussian.Request



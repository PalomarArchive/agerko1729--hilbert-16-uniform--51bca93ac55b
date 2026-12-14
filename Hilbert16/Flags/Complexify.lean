module

public import Hilbert16.Flags.WordSeries
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Complex extension of a real analytic coordinate germ

Expand multilinear coefficients in the coordinate basis and
extend the resulting ordered monomials. The norm loss is at
most exponential in the degree, including in dimension zero.
-/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Flags.Complexify
variable {I : Type*} [Fintype I] {n : ℕ}

def lift (x : I → ℝ) (i : I) : ℂ := x i

theorem analytic_lift (x : I → ℝ) : AnalyticAt ℝ lift x :=
  AnalyticAt.pi (fun i => (Complex.ofRealCLM.analyticAt _).comp
    ((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).analyticAt x))

omit [Fintype I] in
lemma lift_sub (x y : I → ℝ) : lift (x-y) = lift x - lift y := funext fun _ => Complex.ofReal_sub _ _

abbrev Multi (K : Type*) [NontriviallyNormedField K] (I : Type*) [Fintype I] (n : ℕ) :=
  ContinuousMultilinearMap K (fun _ : Fin n => I → K) K

def coord (w : Fin n → I) : Multi ℂ I n :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (w j))

lemma coord_apply (w : Fin n → I) (v : Fin n → I → ℂ) : coord w v = ∏ j, v j (w j) := rfl

lemma norm_coord (w : Fin n → I) : ‖coord w‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  rw [coord_apply,norm_prod,one_mul]
  gcongr with j
  exact norm_le_pi_norm _ _

def extend (P : Multi ℝ I n) : Multi ℂ I n :=
  ∑ w : Fin n → I, (P (fun j => Pi.single (w j) 1):ℂ) • coord w

lemma sum_basis (x : I → ℝ) : (∑ i, x i • Pi.single i (1:ℝ)) = x := by
  simp [← Pi.single_smul,Finset.univ_sum_single]

lemma extend_apply (P : Multi ℝ I n) (x : I → ℝ) :
    extend P (fun _ => lift x) = P (fun _ => x) := by
  conv_rhs => rw [← sum_basis x,ContinuousMultilinearMap.map_sum,Complex.ofReal_sum]
  rw [extend,sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_prod,mul_comm]
  rfl

lemma norm_extend (P : Multi ℝ I n) : ‖extend P‖ ≤ (Fintype.card I:ℝ)^n * ‖P‖ := by
  unfold extend
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _w : Fin n → I, ‖P‖ := Finset.sum_le_sum fun w _ => by
      rw [norm_smul,Complex.norm_real]
      have h : ‖P (fun j => Pi.single (w j) 1)‖ ≤ ‖P‖ := by
        simpa [Pi.norm_single] using P.le_opNorm (fun j => Pi.single (w j) 1)
      exact (mul_le_mul h (norm_coord w) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp

def series (P : FormalMultilinearSeries ℝ (I → ℝ) ℝ) : FormalMultilinearSeries ℂ (I → ℂ) ℂ :=
  fun n => extend (P n)

lemma radius_pos {P : FormalMultilinearSeries ℝ (I → ℝ) ℝ} (hp : 0 < P.radius) : 0 < (series P).radius := by
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  obtain ⟨C,_,hc⟩ := P.norm_mul_pow_le_of_lt_radius hr'
  let M : NNReal := Fintype.card I + 1
  have hm : 0 < M := by unfold M; positivity
  have hq : 0 < r / M := div_pos (ENNReal.coe_pos.mp hr) hm
  refine (ENNReal.coe_pos.mpr hq).trans_le ((series P).le_radius_of_bound C fun n => ?_)
  have hle : (Fintype.card I:ℝ) ≤ M := by simp [M]
  calc
    _ ≤ ((M:ℝ)^n * ‖P n‖) * (↑(r/M):ℝ)^n := by
      refine mul_le_mul_of_nonneg_right ((norm_extend _).trans ?_) (by positivity)
      gcongr
    _ = ‖P n‖ * (r:ℝ)^n := by
      rw [mul_comm _ ‖P n‖,mul_assoc,← mul_pow,NNReal.coe_div,mul_div_cancel₀ _ (NNReal.coe_ne_zero.mpr hm.ne')]
    _ ≤ C := hc n

theorem exists_local {F : (I → ℝ) → ℝ} {x : I → ℝ} (hf : AnalyticAt ℝ F x) :
    ∃ G : (I → ℂ) → ℂ, AnalyticAt ℂ G (lift x) ∧ ∀ᶠ y in 𝓝 x, G (lift y) = F y := by
  obtain ⟨P,hP⟩ := hf
  let Q := series P
  have hQ := (Q.hasFPowerSeriesOnBall (radius_pos hP.radius_pos)).hasFPowerSeriesAt
  let G := fun u => Q.sum (u - lift x)
  refine ⟨G,hQ.analyticAt.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self _),?_⟩
  have ht : Tendsto (fun y => lift y - lift x) (𝓝 x) (𝓝 0) := by
    simpa using (analytic_lift x).continuousAt.tendsto.sub_const (lift x)
  filter_upwards [hP.eventually_hasSum_sub,ht.eventually hQ.eventually_hasSum] with y hy hz
  rw [zero_add] at hz
  apply hz.unique
  have he : (fun n => Q n (fun _ => lift y - lift x)) = (fun n => (P n (fun _ => y-x):ℂ)) := by
    funext n
    rw [← lift_sub]
    exact extend_apply _ _
  rw [he]
  exact hy.mapL Complex.ofRealCLM

end Hilbert16.Flags.Complexify

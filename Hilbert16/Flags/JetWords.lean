module

public import Hilbert16.Flags.WordSeries
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section

/-!
# Taylor words independent of the chosen expansion center

Use the symmetric derivatives in the small arguments. Their
factorial normalization cancels the number of permutations
in the change-of-origin coefficient bound.
-/

noncomputable section
open Set Function Metric Filter Topology
open scoped NNReal ENNReal
namespace Hilbert16.Flags.Generated
variable {K E I : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype I] [DecidableEq I] (f : Space E I K → K)

def jetTuple (u : Tuple I) (y : E) :=
  iteratedFDeriv K u.1 f (y,0) (fun j => basisTerm (u.2 j)) / (u.1.factorial : K)

def jetWord (w : List I) := jetTuple f (List.equivSigmaTuple w)

theorem analytic_jetTuple (u : Tuple I) {y : E} (h : AnalyticAt K f (y,0)) :
    AnalyticAt K (jetTuple f u) y := by
  have hd : ContDiffAt K ⊤ (iteratedFDeriv K u.1 f) (y,0) :=
    (h.contDiffAt (n := ⊤)).iteratedFDeriv_right le_top
  have he := hd.analyticAt.comp (f := fun y => (y,0)) (analyticAt_id.prod analyticAt_const)
  exact (((ContinuousMultilinearMap.apply K (fun _ => Space E I K) K
    (fun j => basisTerm (u.2 j))).analyticAt _).comp he).div_const

def jetTerm (u : Tuple I) (y : E) (z : I → K) := jetTuple f u y * ∏ j, z (u.2 j)

theorem jetTerm_le {y : E} {z : I → K} {r : ℝ} (h : ‖z‖ ≤ r) (u : Tuple I) :
    ‖jetTerm f u y z‖ ≤ ‖jetTuple f u y‖ * r^u.1 := by
  rw [jetTerm,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ _ : Fin u.1, r := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun j _ => (norm_le_pi_norm z (u.2 j)).trans h)
    _ = _ := by simp

variable {f} {p : FormalMultilinearSeries K (Space E I K) K} {a y : E} {r : ℝ≥0∞}

theorem jetTuple_le (hp : HasFPowerSeriesOnBall f p (y,0) r) (u : Tuple I) :
    ‖jetTuple f u y‖ ≤ ‖p u.1‖ := by
  rw [jetTuple,norm_div,RCLike.norm_natCast,div_le_iff₀ (by positivity),
    hp.iteratedFDeriv_eq_sum_of_completeSpace]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin u.1), ‖p u.1‖ := Finset.sum_le_sum fun σ _ => by
      simpa only [norm_basis,Finset.prod_const_one,mul_one] using
        (p u.1).le_opNorm (fun j => basisTerm (u.2 (σ j)))
    _ = _ := by simp [Fintype.card_perm,mul_comm]

theorem jet_sum (hp : HasFPowerSeriesOnBall f p (y,0) r) (m : ℕ) (z : I → K) :
    ∑ v : Fin m → I, jetTerm f ⟨m,v⟩ y z = p m (fun _ => (0,z)) := by
  have he : iteratedFDeriv K m f (y,0) (fun _ => (0,z)) =
      (m.factorial:K) * p m (fun _ => (0,z)) := by
    rw [hp.iteratedFDeriv_eq_sum_of_completeSpace]
    simp [Fintype.card_perm,nsmul_eq_mul]
  have hn : (m.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_div_cancel_left₀ (p m (fun _ => (0,z))) hn,← he,← sum_basis z,
    ContinuousMultilinearMap.map_sum,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ,smul_eq_mul]
  dsimp [jetTerm,jetTuple]
  ring

theorem exists_jetWords (hf : AnalyticAt K f (a,0)) :
    ∃ T : WordExpansion a f, T.coeff = jetWord f := by
  obtain ⟨p,t,hp⟩ := hf
  obtain ⟨r,hr,h₁⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hp.r_pos
  rw [zero_add] at h₁
  obtain ⟨s,hs,h₂⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp h₁
  obtain ⟨C,hC,hM⟩ := origin_majorant p (h₂.trans_le hp.r_le)
  have hfac := factor_pos (I := I)
  let q : ℝ := s / factor I
  have hq : 0 < q := div_pos hs hfac
  have hqs : q ≤ s := div_le_self s.coe_nonneg (by unfold factor; simp)
  let e : List I ≃ Tuple I := List.equivSigmaTuple
  have ht (y) (hy : y ∈ ball a (r:ℝ)) : ‖loc (I := I) (K := K) a y‖₊ ≤ r := by
    apply NNReal.coe_le_coe.mp
    simpa [loc,dist_eq_norm] using (mem_ball.mp hy).le
  have ha (y) (hy : y ∈ ball a (r:ℝ)) : HasFPowerSeriesOnBall f (p.changeOrigin (loc a y))
      (y,0) (t - ‖loc (I := I) (K := K) a y‖₊) := by
    have hh := hp.changeOrigin ((ENNReal.coe_le_coe.mpr (ht y hy)).trans_lt h₁)
    rwa [show (a,0) + loc a y = (y,(0:I → K)) from by simp [loc]] at hh
  have hb (y) (hy : y ∈ ball a (r:ℝ)) (u : Tuple I) :
      ‖jetTuple f u y‖ * q^u.1 ≤ C / factor I ^ u.1 := by
    rw [show q = (s:ℝ) / factor I from rfl,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (jetTuple_le (ha y hy) u)
      (pow_nonneg s.coe_nonneg _)).trans (hM _ (ht y hy) _)) (pow_nonneg hfac.le _)
  refine ⟨⟨r,hr,q,hq,jetWord f,fun w => C / factor I ^ w.length,?_,word_majorant C hC,
    fun y hy w => hb y hy (e w),?_⟩,rfl⟩
  · exact fun w y hy => analytic_jetTuple f _ (ha y hy).analyticAt
  intro y hy z hz
  have hterm : ((0:E),z) ∈ eball 0 (t - ‖loc (I := I) (K := K) a y‖₊) := by
    have he : (‖z‖₊ : ℝ≥0∞) ≤ s := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (hz.trans hqs))
    rw [mem_eball,edist_eq_enorm_sub,sub_zero,enorm_eq_nnnorm,lt_tsub_iff_right,add_comm]
    simpa using (add_le_add (ENNReal.coe_le_coe.mpr (ht y hy)) he).trans_lt h₂
  have hh := (ha y hy).hasSum hterm
  rw [show (y,0) + (0,z) = (y,z) from by simp] at hh
  have hsum : HasSum (fun u => jetTerm f u y z) (f (y,z)) := by
    refine hh.sigma_of_hasSum ?_ ((tuple_majorant C hC).of_norm_bounded
      (fun u => (jetTerm_le f hz u).trans (hb y hy u)))
    intro m
    rw [← jet_sum (ha y hy)]
    exact hasSum_fintype _
  apply e.symm.hasSum_iff.mp
  have he (u : Tuple I) : ((e.symm u).map z).prod = ∏ j, z (u.2 j) := by
    change ((List.ofFn u.2).map z).prod = _
    rw [List.map_ofFn,List.prod_ofFn]; rfl
  simpa only [Function.comp_def,jetWord,show List.equivSigmaTuple = e from rfl,
    Equiv.apply_symm_apply,he,jetTerm] using hsum

end Hilbert16.Flags.Generated

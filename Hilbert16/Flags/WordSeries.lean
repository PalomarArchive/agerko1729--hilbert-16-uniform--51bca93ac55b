module

public import Hilbert16.Flags.Majorant
public import Hilbert16.Flags.Generated

@[expose] public section

/-!
# Analytic expansion in the small arguments alone

Change the origin only in the ordinary variables. Expanding
each homogeneous term on the coordinate vectors yields an
absolutely summable series indexed by words.
-/

noncomputable section
open Set Function Metric
open scoped NNReal ENNReal
namespace Hilbert16.Flags.Generated
variable {K E I : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype I] [DecidableEq I]

abbrev Space (E I K : Type*) := E × (I → K)

def basisTerm (i : I) : Space E I K := (0,Pi.single i 1)

omit [NormedSpace K E] in
theorem norm_basis (i : I) : ‖(basisTerm i : Space E I K)‖ = 1 := by
  simp [basisTerm,Pi.norm_single]

theorem sum_basis (u : I → K) : (∑ i, u i • basisTerm i : Space E I K) = (0,u) := by
  have h (i : I) : u i • basisTerm i = ((0 : E),(Pi.single i (u i) : I → K)) := by
    simp [basisTerm,← Pi.single_smul,smul_eq_mul]
  simp_rw [h]
  change ∑ i, (ContinuousLinearMap.inr K E (I → K)) (Pi.single i (u i)) = _
  rw [← map_sum,Finset.univ_sum_single]
  rfl

variable (p : FormalMultilinearSeries K (Space E I K) K) (a : E)

def loc (y : E) : Space E I K := (y-a,0)

def tupleCoeff (u : Tuple I) (y : E) :=
  p.changeOrigin (loc a y) u.1 (fun j => basisTerm (u.2 j))

theorem analytic_tupleCoeff (u : Tuple I) (y : E) (hy : (‖y-a‖₊:ℝ≥0∞) < p.radius) :
    AnalyticAt K (tupleCoeff p a u) y := by
  have hs := p.hasFPowerSeriesOnBall_changeOrigin u.1 ((zero_le).trans_lt hy)
  have ht : loc (I := I) (K := K) a y ∈ eball 0 p.radius := by
    simpa [mem_eball,edist_eq_enorm_sub,enorm_eq_nnnorm,loc] using hy
  have hg : AnalyticAt K (loc (I := I) (K := K) a) y :=
    (analyticAt_id.sub analyticAt_const).prod analyticAt_const
  exact ((ContinuousMultilinearMap.apply K (fun _ => Space E I K) K
    (fun j => basisTerm (u.2 j))).analyticAt _).comp ((hs.analyticAt_of_mem ht).comp hg)

theorem tupleCoeff_le (u : Tuple I) (y : E) :
    ‖tupleCoeff p a u y‖ ≤ ‖p.changeOrigin (loc a y) u.1‖ := by
  simpa [tupleCoeff,norm_basis] using
    (p.changeOrigin (loc a y) u.1).le_opNorm (fun j => basisTerm (u.2 j))

def tupleTerm (u : Tuple I) (y : E) (z : I → K) :=
  tupleCoeff p a u y * ∏ j, z (u.2 j)

theorem tuple_sum (m : ℕ) (y : E) (z : I → K) :
    ∑ v : Fin m → I, tupleTerm p a ⟨m,v⟩ y z =
      p.changeOrigin (loc a y) m (fun _ => (0,z)) := by
  rw [← sum_basis z,ContinuousMultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [ContinuousMultilinearMap.map_smul_univ,smul_eq_mul,mul_comm]
  rfl

theorem tupleTerm_le {y : E} {z : I → K} {r : ℝ} (h : ‖z‖ ≤ r) (u : Tuple I) :
    ‖tupleTerm p a u y z‖ ≤ ‖tupleCoeff p a u y‖ * r^u.1 := by
  rw [tupleTerm,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ _ : Fin u.1, r := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun j _ => (norm_le_pi_norm z (u.2 j)).trans h)
    _ = _ := by simp

structure WordExpansion (a : E) (f : Space E I K → K) where
  radius : ℝ
  radius_pos : 0 < radius
  span : ℝ
  span_pos : 0 < span
  coeff : List I → E → K
  bound : List I → ℝ
  analytic : ∀ w, AnalyticOnNhd K (coeff w) (ball a radius)
  summable : Summable bound
  majorant : ∀ y ∈ ball a radius, ∀ w, ‖coeff w y‖ * span ^ w.length ≤ bound w
  sums : ∀ y ∈ ball a radius, ∀ z, ‖z‖ ≤ span →
    HasSum (fun w => coeff w y * (w.map z).prod) (f (y,z))

theorem exists_wordExpansion {f : Space E I K → K} (hf : AnalyticAt K f (a,0)) :
    Nonempty (WordExpansion a f) := by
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
  have hy' (y) (hy : y ∈ ball a (r:ℝ)) : ‖y-a‖₊ < r := by
    apply NNReal.coe_lt_coe.mp
    simpa [mem_ball,dist_eq_norm] using hy
  have hb (y) (hy : y ∈ ball a (r:ℝ)) (u : Tuple I) :
      ‖tupleCoeff p a u y‖ * q^u.1 ≤ C / factor I ^ u.1 := by
    have ht : ‖loc (I := I) (K := K) a y‖₊ ≤ r := by simpa [loc] using (hy' y hy).le
    rw [show q = (s:ℝ) / factor I from rfl,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (tupleCoeff_le p a u y)
      (pow_nonneg s.coe_nonneg _)).trans (hM _ ht _)) (pow_nonneg hfac.le _)
  refine ⟨⟨r,hr,q,hq,fun w => tupleCoeff p a (e w),fun w => C / factor I ^ w.length,
    ?_,word_majorant C hC,fun y hy w => hb y hy (e w),?_⟩⟩
  · intro w y hy
    exact analytic_tupleCoeff p a _ _ ((ENNReal.coe_lt_coe.mpr (hy' y hy)).trans_le
      (h₁.le.trans hp.r_le))
  · intro y hy z hz
    have hloc : (‖loc (I := I) (K := K) a y‖₊ : ℝ≥0∞) ≤ r := by
      simpa [loc] using ENNReal.coe_le_coe.mpr (hy' y hy).le
    have hterm : ((0:E),z) ∈ eball 0 (t - ‖loc (I := I) (K := K) a y‖₊) := by
      have he : (‖z‖₊ : ℝ≥0∞) ≤ s := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (hz.trans hqs))
      rw [mem_eball,edist_eq_enorm_sub,sub_zero,enorm_eq_nnnorm,lt_tsub_iff_right,add_comm]
      simpa using (add_le_add hloc he).trans_lt h₂
    have hh := (hp.changeOrigin (hloc.trans_lt h₁)).hasSum hterm
    have ht : (a,0) + loc a y + (0,z) = (y,z) := by simp [loc]
    rw [ht] at hh
    have hsum : HasSum (fun u => tupleTerm p a u y z) (f (y,z)) := by
      refine hh.sigma_of_hasSum ?_ ((tuple_majorant C hC).of_norm_bounded
        (fun u => (tupleTerm_le p a hz u).trans (hb y hy u)))
      intro m
      rw [← tuple_sum]
      exact hasSum_fintype _
    apply e.symm.hasSum_iff.mp
    have he (u : Tuple I) : ((e.symm u).map z).prod = ∏ j, z (u.2 j) := by
      change ((List.ofFn u.2).map z).prod = _
      rw [List.map_ofFn,List.prod_ofFn]; rfl
    simpa only [Function.comp_def,Equiv.apply_symm_apply,he,tupleTerm] using hsum

end Hilbert16.Flags.Generated

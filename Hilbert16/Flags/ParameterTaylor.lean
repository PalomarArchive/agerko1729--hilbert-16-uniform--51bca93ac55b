module

public import Hilbert16.Flags.BandTaylor
public import Hilbert16.Transfer.Layer.Jets

@[expose] public section

/-! Taylor estimates for parameter families with a common complex radius. -/

noncomputable section
open Function Filter Set Metric Topology
namespace Hilbert16.Flags.Generated
open Transfer.AnalyticSeries TrialSegment
variable {I : Type} [Fintype I] [DecidableEq I] {f : (I → ℂ) → ℂ} {b z : I → ℂ} {r M : ℝ}

omit [DecidableEq I] in
lemma translated_bound (h : Bound f b (2*r) M) : Bound (translated f) (b,0) r M := by
  have hh (x : (I → ℂ) × (I → ℂ)) (hx : x ∈ closedBall (b,0) r) :
      x.1+x.2 ∈ closedBall b (2*r) := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,dist_zero_right] at hx
    rw [mem_closedBall,dist_eq_norm,show x.1+x.2-b=(x.1-b)+x.2 by abel]
    rw [dist_eq_norm] at hx
    linarith only [norm_add_le (x.1-b) x.2,hx.1,hx.2]
  exact ⟨fun x hx => (h.hol _ (hh x hx)).comp_of_eq (analyticAt_fst.add analyticAt_snd) rfl,
    fun x hx => h.norm _ (hh x hx)⟩

lemma divided_bound (h : Bound f b (2*r) M) (hr : 0 < r) (w : List I) :
    ‖divided f w b‖ ≤ Real.exp 1*M*(Real.exp 1/r)^w.length := by
  have hh := translated_bound h
  exact (jetTuple_le (hh.series hr) (List.equivSigmaTuple w)).trans (hh.jet_norm hr w.length)

lemma level_words (j : ℕ) : TrialSegment.level I j = Finset.univ.image (List.ofFn : (Fin j → I) → List I) := by
  ext w
  rw [mem_level,Finset.mem_image]
  constructor
  · rintro rfl; exact ⟨w.get,Finset.mem_univ _,List.ofFn_get _⟩
  rintro ⟨_,_,rfl⟩; exact List.length_ofFn

lemma taylor_sum {p : FormalMultilinearSeries ℂ ((I → ℂ) × (I → ℂ)) ℂ} {s : ENNReal}
    (hp : HasFPowerSeriesOnBall (translated f) p (b,0) s) (z : I → ℂ) (N : ℕ) :
    taylor f b z N = ∑ j ∈ Finset.range N, p j (fun _ => (0,z)) := by
  rw [taylor,sum_short]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [level_words,Finset.sum_image List.ofFn_injective.injOn,← jet_sum hp]
  refine Finset.sum_congr rfl fun v _ => ?_
  have he : List.equivSigmaTuple (List.ofFn v) = (⟨j,v⟩ : Tuple I) :=
    List.equivSigmaTuple.apply_symm_apply ⟨j,v⟩
  rw [divided,jetWord,he,List.map_ofFn,List.prod_ofFn]; rfl

theorem taylor_bound (h : Bound f b (2*r) M) (hr : 0 < r)
    (hz : (Real.exp 1/r)*‖z‖ ≤ 1/2) (N : ℕ) :
    ‖f (b+z)-taylor f b z N‖ ≤ 2*Real.exp 1*M*((Real.exp 1/r)*‖z‖)^N := by
  have hh := translated_bound h
  have hp := hh.series hr
  let p := Transfer.AnalyticSeries.jet (translated f) (b,0)
  let a := (Real.exp 1/r)*‖z‖
  have ha : 0 ≤ a := by unfold a; positivity
  have hM := hh.nonneg hr.le
  have hv : (0,z) ∈ eball (0 : Space (I → ℂ) I ℂ) (rad r) := by
    rw [eball_coe,mem_ball_zero_iff,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg z),
      rad_eq hr,lt_div_iff₀ (Real.exp_pos _)]
    rw [div_mul_eq_mul_div,div_le_iff₀ hr] at hz
    linarith
  have hs : HasSum (fun j => p j (fun _ => (0,z))) (f (b+z)) := by
    simpa only [Prod.mk_add_mk,add_zero,zero_add,translated] using hp.hasSum hv
  have hterm (j : ℕ) : ‖p j (fun _ => (0,z))‖ ≤ Real.exp 1*M*a^j := by
    have hu := (p j).le_opNorm (fun _ => (0,z))
    simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg z),Finset.prod_const,Finset.card_fin] at hu
    refine hu.trans ((mul_le_mul_of_nonneg_right (hh.jet_norm hr j) (by positivity)).trans_eq ?_)
    unfold a
    rw [mul_pow,mul_assoc]
  rw [taylor_sum hp]
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (Real.exp 1*M*a^N)
  have htail := (hasSum_nat_add_iff' N).mpr hs
  refine (htail.norm_le_of_bounded hg (fun j => (hterm _).trans ?_)).trans_eq ?_
  · rw [add_comm j N,pow_add,← mul_assoc]
    gcongr
  change (Real.exp 1*M*a^N)*(1-1/2)⁻¹ = 2*Real.exp 1*M*a^N
  ring

end Hilbert16.Flags.Generated

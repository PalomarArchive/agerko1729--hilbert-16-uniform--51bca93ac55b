module

public import Hilbert16.Transfer.Freeze.Action
public import Hilbert16.Flags.Freezing.Atom

@[expose] public section

/-! Perturbations of the scale and ordinary variables preserve the
logarithmic cone of a one-rate endpoint. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.One.Domain
variable {X Y : Type} {l : Filter X} {m : Filter Y} {Q R : X → ℂ} {u : Y → X}

lemma pull (h : Domain l Q) (hu : Tendsto u m l) : Domain m (Q ∘ u) :=
  ⟨h.large.comp hu,h.cone.comp hu⟩

lemma nearby (h : Domain l Q) (hd : Tendsto (fun x => R x-Q x) l (𝓝 0)) : Domain l R := by
  have hz := hd.norm
  rw [norm_zero] at hz
  have hs := hz.eventually (eventually_le_nhds one_pos)
  constructor
  · refine tendsto_atTop.mpr fun C => ?_
    filter_upwards [h.large.eventually_ge_atTop (C+1),hs] with x hx hs
    rw [norm_sub_rev] at hs
    linarith [norm_sub_norm_le (Q x) (R x)]
  refine tendsto_atTop.mpr fun C => ?_
  filter_upwards [h.large.eventually_ge_atTop (Real.exp 1),hs,h.cone.eventually_ge_atTop (2*|C|+1)] with x hx hs hc
  have hQ := norm_nonneg (Q x)
  have hR := norm_nonneg (R x)
  have h₁ : 1 ≤ Real.log (2+‖Q x‖) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have h₂ : 0 < Real.log (2+‖R x‖) := Real.log_pos (by linarith)
  have h₃ : Real.log (2+‖R x‖) ≤ 2*Real.log (2+‖Q x‖) := by
    rw [two_mul,← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith [norm_sub_norm_le (R x) (Q x)])
  have hh := (Complex.abs_re_le_norm (R x-Q x)).trans hs
  rw [Complex.sub_re,abs_le] at hh
  rw [le_div_iff₀ (zero_lt_one.trans_le h₁)] at hc
  rw [le_div_iff₀ h₂]
  linarith [mul_le_mul_of_nonneg_left h₃ (abs_nonneg C),mul_le_mul_of_nonneg_right (le_abs_self C) h₂.le]

end Hilbert16.Transfer.One.Domain


open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}

variable {T : L.Moving m A B U p} {ord : β × ℂ → Y} {V : Set Y}

omit [NormedSpace ℝ Y] in
lemma Moving.Inputs.halo_set [m.NeBot] [ProperSpace Y] (ho : T.Inputs bg J V ord) (hJ : IsOpen J) (i e) :
    ∃ K ⊆ J,IsCompact K ∧ ∀ᶠ v in T.halo ord i e,v.2.2 ∈ K := by
  obtain ⟨K,hk,hv,hs⟩ := exists_compact_between ho.band.compact hJ ho.subset
  exact ⟨K,hs,hk,(ho.band.halo_open i e isOpen_interior hv).mono fun _ hx => interior_subset hx⟩

namespace Model
variable (P : L.Model bg J)
omit [NormedSpace ℝ Y] in
lemma action_lower (hi : P.r ≤ i) (z : Point n Y) : P.action (lowerPoint i z) = P.action z := by
  unfold action charge
  rw [show (lowerPoint i z).1 P.r = z.1 P.r from ite_eq_left hi]
  refine congrArg (fun x => P.ρ*z.1 P.r+(x+P.a z.2)) (Finset.sum_congr rfl fun j hj => ?_)
  rw [show (lowerPoint i z).1 j = z.1 j from ite_eq_left ((Finset.mem_Iio.mp hj).le.trans hi)]

omit [NormedSpace ℝ Y] in
lemma action_analytic (hz : z.2 ∈ J) : AnalyticAt ℂ P.action z := by
  have hp (j : Fin (n+1)) : AnalyticAt ℂ (fun u : Point n Y => u.1 j) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt _).comp analyticAt_fst
  exact (analyticAt_const.mul (hp P.r)).add ((Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul (hp j))).add
    ((P.affine _ hz).comp_of_eq analyticAt_snd rfl))

omit [NormedSpace ℝ Y] in
lemma halo_domain [m.NeBot] (ho : T.Inputs bg J V ord) (hs : P.Safe A) (hi : P.r ≤ i) (e : ℝ) :
    One.Domain (T.halo ord i e) (fun v => P.action v.2) := by
  obtain ⟨_,hC⟩ := P.ordinary ho
  have hb := hC.restrict (T.zone_le (Fin.zero_le P.r) 0)
  have hq := T.action_domain P.c hs.1 hs.2.2.1 hb.bound
  refine (hq.pull ((T.halo_zone ord i e).mono_right (T.zone_le hi 0))).nearby ?_
  have ht := (T.coord_gap ord i e hi).const_mul (P.ρ:ℂ)
  have hh := tendsto_finsetSum (Finset.Iio P.r) fun j hj =>
    (T.coord_gap ord i e ((Finset.mem_Iio.mp hj).le.trans hi)).const_mul (P.c j:ℂ)
  have hv := (ho.ord_change i e P.affine).gap (T.halo_large ord i e)
  have hu := ht.add (hh.add hv)
  simp only [mul_zero,Finset.sum_const_zero,add_zero] at hu
  refine hu.congr' (.of_forall fun v => ?_)
  simp only [mul_sub,Finset.sum_sub_distrib,action,charge,Moving.action,Moving.layer,comp_apply]
  ring

omit [NormedSpace ℝ Y] in
lemma local_endpoint {y : Y} (hy : y ∈ J) :
    ∃ N : ℕ, ∀ u ∈ J, dist u y < 1/((N:ℝ)+1) → ∀ Q : ℂ,
      N ≤ ‖Q‖ → N ≤ Q.re / Real.log (2+‖Q‖) →
      AnalyticAt ℂ P.endpt (Q,u) ∧ ‖P.endpt (Q,u)‖ ≤ N := by
  by_contra h
  simp only [not_exists,not_forall] at h
  choose u hu hd Q hQ hh he using h
  have ht : Tendsto u atTop (𝓝 y) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (hd i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have ha : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq : One.Domain atTop Q := ⟨tendsto_atTop_mono hQ ha,tendsto_atTop_mono hh ha⟩
  obtain ⟨⟨C,hc⟩,_⟩ := P.endpoint u Q hq
    ⟨_,insert_subset hy (range_subset_iff.mpr hu),ht.isCompact_insert_range,.of_forall fun i => mem_insert_of_mem _ (mem_range_self i)⟩
  obtain ⟨i,hi,hc⟩ := ((ha.eventually_ge_atTop C).and hc).exists
  exact he i ⟨hc.1,hc.2.trans hi⟩

theorem freezing_value [IsScalarTower ℝ ℂ Y]
    (hJ : IsOpen J) (hs : ∀ A ≥ M,P.Safe A) (hi : P.r ≤ i) : L.FreezingOn M bg J i P.value := by
  refine FreezingOn.of_halo (G := P.value) (fun z _ => ?_) ?_
  · simp only [value,P.action_lower hi];rfl
  intro β m _ A B U p T ord K hA ho
  refine .of_forall fun e => ?_
  have hq := P.halo_domain ho (hs A hA) hi e
  refine ⟨1,ho.band.halo_compact i e fun u hu y hy _ ht => ?_⟩
  obtain ⟨N,hN⟩ := P.local_endpoint (ho.subset hy)
  filter_upwards [ht.eventually (hJ.mem_nhds (ho.subset hy)),
    ht.eventually (Metric.ball_mem_nhds y (show 0 < 1/((N:ℝ)+1) by positivity)),
    (hq.large.mono_left hu).eventually_ge_atTop N,(hq.cone.mono_left hu).eventually_ge_atTop N,
    ((T.halo_large ord i e).mono_left hu).eventually_ge_atTop N] with v hy hb hq hh hv
  obtain ⟨ha,hr⟩ := hN _ hy hb _ hq hh
  exact ⟨ha.comp_of_eq ((P.action_analytic hy).prod analyticAt_snd) rfl,
    hr.trans (by simpa only [one_mul] using (show (N:ℝ) ≤ Real.exp (1+T.re i v.1) by
      linarith [Real.add_one_le_exp (1+T.re i v.1)]))⟩

end Model
end Hilbert16.Flags.Layout

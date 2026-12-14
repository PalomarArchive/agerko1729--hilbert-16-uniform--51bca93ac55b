module

public import Hilbert16.Transfer.Slopes.Budget

@[expose] public section

/-! On the leading transition, the whole opposite-charge
series can be used without a numerical cutoff. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster
def phase (x : Point n Y) := ((P.slope x,P.admits.damping (P.W x)),x.2)
def prefactor (j k : ℕ) (x : Point n Y) := P.admits.prefactor j k (P.slope x) (P.Q x)
def partialTerm (j k : ℕ) (x : Point n Y) := P.prefactor j k x *
  ∑ i ∈ Finset.range (P.radius x+1), P.admits.entry j k i (P.phase x)
def fullTerm (j k : ℕ) (x : Point n Y) := P.prefactor j k x * P.admits.packet j k (P.phase x)
def full (N : ℕ) := ∑ j ∈ Finset.range (N+1), ∑ k ∈ P.admits.degrees j, P.fullTerm j k
def frozenAt (N : ℕ) (x : Point n Y) := P.truncate (P.R.ω*N) (P.R.ω*P.radius x) x

lemma frozen_eq (N : ℕ) (x : Point n Y) (hh : P.slope x*P.Q x=P.W x) :
    P.frozenAt N x = ∑ j ∈ Finset.range (N+1), ∑ k ∈ P.admits.degrees j, P.partialTerm j k x := by
  change F.keep _ ((P.slope x,P.Q x),x.2) = _
  rw [cut,P.admits.read,hh]
  rfl

lemma prefactor_bound {x : Point n Y} {t : ℝ} (ht : P.R.Zone F.A t (P.slope x) (P.Q x)) (j k : ℕ) :
    ‖P.prefactor j k x‖ ≤ ‖P.Q x‖^k := by
  rw [prefactor,Family.Small.prefactor,norm_mul,exp_total,norm_pow]
  have he := ht.angle (show P.R.charge j 0 ∈ P.R.S from ⟨j,0,rfl⟩)
  refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact neg_nonpos.mpr ((mul_nonneg ht.2.1.le (norm_nonneg _)).trans he)

variable (h : T.Inputs bg J K ord) (hs : P.Safe A) {edge : Filter (β × ℂ)} (he : T.Border r edge)
include h hs he

lemma tail_term (j k : ℕ) (d : ℝ) :
    Expansion.Estimate edge (T.re r)
      (T.eval ord (P.fullTerm j k)-T.eval ord (P.partialTerm j k)) d := by
  have hp := F.B.pos
  obtain ⟨N,hN⟩ := exists_nat_gt (4*(P.R.ω*j)/F.A)
  rw [div_lt_iff₀ hp] at hN
  have hn : 4*(P.R.ω*j) ≤ F.A*(N+1) := by linarith
  have hv := he.zone
  let D := 2*|d|/P.ρ
  have hd : 0 ≤ D := div_nonneg (by positivity) P.rate.le
  let C := 2*(∑' w,F.B.weightOf w)
  refine ⟨C,?_⟩
  filter_upwards [P.reserve h hs he N,(P.loss h hs N).filter_mono hv,
    P.pays h hs he (D+(N+2)+k),(P.lower h hs).filter_mono hv,(P.region h hs).filter_mono hv,
    ((h.band.higher (Fin.zero_le r)).mem).filter_mono hv,((T.re_large r 0).eventually_ge_atTop 0).filter_mono hv]
    with x hr hl ht hq hz hx hh
  let y := T.point ord x
  let f := (P.Q y).re
  let v := (P.W y).re
  let u := ((P.radius y:ℝ)+1)*P.R.ω*v/2
  have hb := hr.tail (h.subset hx) hn k (P.radius y+1)
  have hi : 2*P.admits.factor N (P.gap y) ≤ Real.exp C*(Real.exp f)^(N+2) := by
    have hg := pow_le_pow_left₀ (zero_le_one.trans P.admits.scale_one) hl.1 (N+2)
    have hc : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
    unfold Family.Small.factor
    rw [mul_left_comm]
    exact (mul_le_mul hg hc (mul_nonneg zero_le_two (tsum_nonneg F.B.wpos)) (by positivity)).trans_eq (mul_comm _ _)
  have hj : ‖P.prefactor j k y‖ ≤ (Real.exp f)^k :=
    (P.prefactor_bound hz j k).trans (pow_le_pow_left₀ (norm_nonneg _) hl.2 k)
  have ha : d*T.re r x ≤ D*f := by
    have heq : D*(P.ρ/2)=|d| := by unfold D; field_simp [P.rate.ne']
    have he' := mul_le_mul_of_nonneg_left hq hd
    rw [← mul_assoc,heq] at he'
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) hh).trans he'
  change ‖P.fullTerm j k y-P.partialTerm j k y‖ ≤ _
  rw [fullTerm,partialTerm,← mul_sub,norm_mul]
  rw [Nat.cast_add,Nat.cast_one,neg_mul,neg_mul,neg_div] at hb
  change _ ≤ 2*P.admits.factor N (P.gap y)*Real.exp (-u) at hb
  refine (mul_le_mul hj (hb.trans (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le))
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp,Nat.cast_add,Nat.cast_ofNat]
  change (D+(N+2)+k)*f ≤ u at ht
  linarith only [ht,ha]

theorem leading (N : ℕ) (hN : 0 < N) : Expansion.Estimate edge (T.re r)
    (T.eval ord P.value - T.eval ord (P.full N)) (P.R.ω*N*P.ρ/16) := by
  let d := P.R.ω*N*P.ρ/16
  have hv := he.zone
  obtain ⟨C,hC⟩ := P.frozen h hs he (mul_pos P.R.pos (Nat.cast_pos.mpr hN)) (by norm_num : 0 < (1/2:ℝ))
  have hf : Expansion.Estimate edge (T.re r)
      (T.eval ord P.value-T.eval ord (P.frozenAt N)) d := by
    refine ⟨C,?_⟩
    filter_upwards [hC,(P.ceiling h hs).filter_mono hv] with x hC ht
    exact hC _ ht.1 ht.2
  have hg : Expansion.Estimate edge (T.re r)
      (T.eval ord (P.full N)-T.eval ord (P.frozenAt N)) d := by
    have ht := Expansion.Estimate.sum (s := Finset.range (N+1)) (fun j _ =>
      Expansion.Estimate.sum (s := P.admits.degrees j) (fun k _ => P.tail_term h hs he j k d))
    refine ht.mono ?_
    filter_upwards [(P.ratio_mul h hs).filter_mono hv] with x hx
    simp only [Pi.sub_apply,Moving.eval,full,Finset.sum_apply,P.frozen_eq _ _ hx,Finset.sum_sub_distrib,le_refl]
  simpa only [sub_sub_sub_cancel_right] using hf.sub hg

end SmallSlope
end Hilbert16.Flags.Layout

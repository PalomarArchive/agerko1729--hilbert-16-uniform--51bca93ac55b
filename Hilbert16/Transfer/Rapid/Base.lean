module

public import Hilbert16.Transfer.Rapid.Arguments

@[expose] public section

/-! Decay and regularity of the analytic packet arguments
throughout the slow band. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}

open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Cluster.Rapid
variable {I' : Type*} {M' : Cluster.Letters I'} {F' : Cluster.Family M' J}
  {C D : ℝ}
variable {P} (S : Scheme F' P.R.ω) (ht : P.Saturated t) (h : T.Inputs bg J K ord)
  (hs : P.Prepared A) (hk : t ≤ i) (hi : i < r) (hv : P.s ≤ i) (hq : q ≤ i)


include h hs hv

lemma amp_decay : ∀ᶠ x in T.points 0 (T.annulus i),
    ‖(P.baseAt (T.point ord x)).1.1‖ ≤ Real.exp (-P.R.ω/2*(T.eval ord P.W x).re) := by
  have hl := (T.annulus_zone i 0).trans (T.zone_le hv 0)
  filter_upwards [(P.slow_mod h hs.1).filter_mono hl,(P.slow_poly h hs.1 (8/P.R.ω) 1).filter_mono hl] with x hu hn
  rw [pow_one,div_mul_eq_mul_div,div_lt_iff₀ P.R.pos] at hn
  change ‖amp P.R.ω (T.eval ord P.W x)‖ ≤ _
  rw [norm_amp]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  linarith

lemma amps_zero : Tendsto (fun x => (P.baseAt (T.point ord x)).1) (T.points 0 (T.annulus i)) (𝓝 0) := by
  let v := T.points 0 (T.annulus i)
  have hz := slow_large h hs hv
  have hw : Tendsto (fun x => ‖T.eval ord P.W x‖) v atTop :=
    tendsto_atTop_mono' _ (.of_forall fun x => (le_abs_self _).trans (Complex.abs_re_le_norm _)) hz
  have hh := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hz.const_mul_atTop (half_pos P.R.pos)))
  have h₁ : Tendsto (fun x => (P.baseAt (T.point ord x)).1.1) v (𝓝 0) :=
    squeeze_zero_norm' (amp_decay h hs hv) (by simpa only [Function.comp_def,neg_div,neg_mul] using hh)
  have h₂ : Tendsto (fun x => (T.eval ord P.W x)⁻¹) v (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [norm_inv]
    exact tendsto_inv_atTop_zero.comp hw
  exact h₁.prodMk_nhds h₂

lemma base_mem (a : ℕ) : ∀ᶠ x in T.points 0 (T.annulus i), P.baseAt (T.point ord x) ∈ S.BaseDomain 1 a := by
  have hu := amps_zero h hs hv
  have ha := hu.snd_nhds.norm.eventually_lt_const (by simp : ‖(0:ℂ)‖ < 1)
  have hb := (hu.fst_nhds.norm.const_mul (3*Cluster.Rapid.rate P.R.ω 1 a)).eventually_lt_const (by simp : 3*Cluster.Rapid.rate P.R.ω 1 a*‖(0:ℂ)‖ < 1/2)
  filter_upwards [ha,hb,(h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)] with x hx hy hz
  exact ⟨hx,hy,h.subset hz⟩

lemma base_hol : ∀ᶠ x in T.points 0 (T.annulus i),
    AnalyticAt ℂ (fun y : ℂ × Y => P.baseAt (fun j => T.Z j (x.1,y.1),y.2)) (x.2,ord x) := by
  filter_upwards [P.E.high_joint h hv P.σ,(slow_large h hs hv).eventually_gt_atTop 0] with x hu hx
  have he : T.eval ord P.W x ≠ 0 := by intro hz; simp [hz] at hx
  exact (((hu.pow 2).mul (analyticAt_const.mul hu).cexp).prod (hu.inv he)).prod analyticAt_snd

end SmallSlope
end Hilbert16.Flags.Layout

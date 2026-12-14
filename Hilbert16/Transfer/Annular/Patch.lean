module

public import Hilbert16.Transfer.Annular.Inner
public import Hilbert16.Transfer.Annular.Bound

@[expose] public section

/-! Annular growth with a finite inverse-height loss suffices
to obtain ordinary growth after every normalization. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}

open Expansion CauchyGreen
variable [m.NeBot]

lemma edge_fringe (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hh : ∀ᶠ x in T.points k (T.fringe i (3*ε)), |x.2.im|^N * ‖F x‖ ≤ Real.exp (H*T.re (prev i) x + K)) :
    ∀ᶠ x in T.points k (T.edge i ε),
      ‖(T.guard i N*T.patch i ε G F) x‖ ≤ Real.exp (H*T.re (prev i) x+K) := by
  have ht := (T.edge_collar k i (TestPath.full he)).trans (T.collar_rim hi k he)
  filter_upwards [hh.filter_mono ((T.edge_collar k i (TestPath.full he)).trans (T.collar_fringe hi k he)),(T.here _ _).filter_mono ht,T.here _ _] with x hx hm hu
  let D := T.D x.1
  have heq : T.blend i ε x = 0 := D.blend_edge (TestPath.full he) hu.1.1 hu.1.2
  rw [Pi.mul_apply,T.patch_outer heq,norm_mul,guard,norm_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (D.guard_outer (D.core_sector i (TestPath.full he) hu.1.1) hm.1) _) (norm_nonneg _)).trans hx

lemma patch_edge_guard (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hh : ∀ᶠ x in T.points k (T.rim i), |x.2.im|^N * ‖F x‖ ≤ Real.exp (H*T.re (prev i) x + K)) :
    ∀ᶠ x in T.points k (T.edge i ε),
      ‖(T.guard i N*T.patch i ε G F) x‖ ≤ Real.exp (H*T.re (prev i) x+K) :=
  T.edge_fringe hi he (hh.filter_mono (T.fringe_rim _ _ (TestPath.triple_margin he)))

section
variable (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
  (hg : T.Regular i k (T.core i ε) G) (hf : T.PoleRegular (prev i) k (T.fringe i (3*ε)) F)
  (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F))
include hi he hg hf hs

lemma height_fringe :
    ∃ (N : ℕ) (H : ℝ), 0 ≤ H ∧ ∃ K ≥ 0, ∀ᶠ x in m, ∀ z ∈ T.zone (prev i) x, T.stage k x+9 ≤ z.re →
      |z.im|^N * ‖T.patch i ε G F (x,z)‖ ≤ Real.exp (H*T.re (prev i) (x,z)+K) := by
  obtain ⟨N,H,hH,K,hK,hh⟩ := hf.growth
  have h₁ := T.guard_fringe hi he hg hf hs hH hK hh
  have h₂ := T.propagate_before (prev_lt hi) (TestPath.full he) hH hK h₁ (T.edge_fringe hi he hh)
  have ht := TestPath.shiftLoss_nonneg B
  have hl : 0 ≤ Real.log (1024^N) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  refine ⟨2*N,H,hH,K+2*H+TestPath.shiftLoss B+Real.log (1024^N),by positivity,?_⟩
  filter_upwards [T.every.mp hh,h₂,T.every.mp (T.height_small (prev i) k)] with x hF hG hh z hz hu
  have hu' : T.stage k x ≤ z.re := by linarith
  let D := T.D x
  by_cases hc : z ∈ D.core i ε
  · have hp := (D.guard_inner (D.core_sector i (TestPath.full he) hc)).2
    have hw := pow_le_pow_left₀ (sq_nonneg _) hp N
    rw [← pow_mul,mul_pow,← norm_pow] at hw
    have hv := hG _ hc hu
    rw [Pi.mul_apply,norm_mul] at hv
    refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
    rw [← add_assoc (H*_) _ (Real.log _),Real.exp_add _ (Real.log _),Real.exp_log (by positivity),mul_comm]
    rfl
  have hn : z ∉ D.core i (3*ε) := fun h => hc (D.core_antitone (TestPath.triple_margin he)
    (TestPath.full he) (by linarith [he.1]) h)
  have heq : T.blend i ε (x,z) = 0 := (D.blend_zero (TestPath.full he) hc).eq_of_nhds
  rw [T.patch_outer heq]
  have hq := pow_le_pow_of_le_one (abs_nonneg z.im) (hh _ hz hu') (show N ≤ 2*N by omega)
  exact ((mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans (hF _ ⟨hz,hn⟩ hu')).trans (Real.exp_le_exp.mpr (by linarith))

theorem poles_fringe : T.Regular (prev i) (k+1) (T.zone (prev i)) (T.patch i ε G F) := by
  let g := T.patch i ε G F
  let V := T.zone (prev i)
  have ha : T.Smooth k V g := (T.patch_at_fringe he hg.smooth hf.smooth).mono fun _ hz => hz.formula.1
  have hd := T.patch_costs_fringe hi he hg hf.smooth hf.costs hs
  have hl := T.later (O := V) (Nat.le_succ k)
  refine ⟨ha.filter_mono hl,?_,hd.restrict hl⟩
  obtain ⟨N,H,hH,K,hK,hG⟩ := T.height_fringe hi he hg hf hs
  refine ⟨_,le_trans (by linarith) (TestPath.upgradeC_le hH),_,hK.trans (TestPath.upgradeK_le N _),T.every.mpr ?_⟩
  have hR := T.radius_bound (prev i) (k+1) (2*N) one_pos
  filter_upwards [hG,T.every.mp ha,T.every.mp (hd.envelope B),T.every.mp hR] with x hG ha hd hR z hz hu
  let D := T.D x
  have hb := T.back k x
  refine D.upgrade (i := prev i) (G := sectionAt x g) (c := T.stage k x+9) (by linarith) hH hK N ?_ hG hz ?_ ?_
  · intro w hw hc
    have hh : T.stage k x ≤ w.re := by linarith
    exact ⟨ha _ hw hh,(hd _ hw hh).trans (Real.exp_le_one_iff.mpr (by linarith))⟩
  · rw [T.shift] at hu; linarith
  simpa only [one_mul,pow_mul,re,Z] using hR z hz hu

end

variable (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
  (hg : T.Regular i k (T.core i ε) G) (hf : T.PoleRegular (prev i) k (T.rim i) F)
  (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F))
include hi he hg hf hs

lemma patch_height :
    ∃ (N : ℕ) (H : ℝ), 0 ≤ H ∧ ∃ K ≥ 0, ∀ᶠ x in m, ∀ z ∈ T.zone (prev i) x, T.stage k x+9 ≤ z.re →
      |z.im|^N * ‖T.patch i ε G F (x,z)‖ ≤ Real.exp (H*T.re (prev i) (x,z)+K) :=
  T.height_fringe hi he hg (hf.restrict (T.fringe_rim _ _ (TestPath.triple_margin he))) hs

theorem patch_poles : T.Regular (prev i) (k+1) (T.zone (prev i)) (T.patch i ε G F) :=
  T.poles_fringe hi he hg (hf.restrict (T.fringe_rim _ _ (TestPath.triple_margin he))) hs

end Hilbert16.Flags.Layout.Moving

module

public import Hilbert16.Transfer.Annular.Guard

@[expose] public section

/-! Lower the growth scale in the core after division
by a fixed power of the current logarithm. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}

open Expansion CauchyGreen

def guard (i : Fin (n+1)) (N : ℕ) (x : β × ℂ) := (T.D x.1).guard i x.2 ^ N

lemma guard_good [m.NeBot] (i k N) (he : ε ∈ Ioc (0:ℝ) 1) : ∀ᶠ x in T.points k (T.core i ε),
    AnalyticAt ℂ (sectionAt x.1 (T.guard i N)) x.2 ∧ ‖T.guard i N x‖ ≤ 1 :=
  ((T.here _ _).filter_mono (T.core_zone i k he)).mono fun x hx => by
    let D := T.D x.1
    obtain ⟨hh,_⟩ := D.guard_inner (D.zone_sector _ hx.1)
    exact ⟨(D.guard_hol hx.1).pow _,by rw [guard,norm_pow]; exact pow_le_one₀ (norm_nonneg _) hh⟩

variable [m.NeBot]

lemma guard_fringe (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : T.Regular i k (T.core i ε) G) (hf : T.PoleRegular (prev i) k (T.fringe i (3*ε)) F)
    (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F))
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hh : ∀ᶠ x in T.points k (T.fringe i (3*ε)), |x.2.im|^N * ‖F x‖ ≤ Real.exp (H*T.re (prev i) x + K)) :
    T.Estimate i k (T.core i ε) (T.guard i N * T.patch i ε G F) := by
  let w := T.guard i N
  let g := T.patch i ε G F
  let V := T.core i ε
  have ht := T.nested (prev_lt hi) k (TestPath.full he)
  have ha : T.Smooth k V g := ((T.patch_at_fringe he hg.smooth hf.smooth).mono fun _ hz => hz.formula.1).filter_mono ht
  have hd := (T.patch_costs_fringe hi he hg hf.smooth hf.costs hs).restrict ht
  have hw := T.guard_good i k N (TestPath.full he)
  refine ⟨?_,?_,fun R => ?_⟩
  · filter_upwards [hw,ha] with x hw ha using hw.1.restrictScalars.contDiffAt.mul ha
  · obtain ⟨C,hC,J,hJ,hG⟩ := hg.growth
    refine ⟨C+H,by positivity,J+K+1,by positivity,?_⟩
    filter_upwards [T.here _ _,(T.here _ _).filter_mono ht,hG,hw,T.points_on hh _,
      T.core_order (prev_lt hi) (TestPath.full he) one_pos k] with x hz hv hg hw hf hh
    let D := T.D x.1
    let X := (T.Z i x).re
    let Y := (C+H)*X+(J+K)
    have hc := D.core_sector _ (TestPath.full he) hz.1
    have hx : 0 ≤ X := D.nonneg hc
    have h₁ : ‖w x‖*‖G x‖ ≤ Real.exp Y := (mul_le_of_le_one_left (norm_nonneg _) hw.2).trans
      (hg.trans (Real.exp_le_exp.mpr (by change C*X+J ≤ Y; unfold Y; linarith [mul_nonneg hH hx])))
    rw [Pi.mul_apply,norm_mul,← add_assoc]
    refine le_trans ?_ (TestPath.two_exp Y)
    by_cases h : x.2 ∈ D.core i (3*ε)
    · have heq : T.blend i ε x = 1 := (D.blend_fringe he ((T.back _ _).trans_le hz.2) h).eq_of_nhds
      rw [T.patch_inner heq]
      exact h₁.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hn : x.2 ∉ D.core i 1 := fun hx => h (D.core_antitone ⟨one_pos,le_rfl⟩
      (TestPath.triple_margin he) (TestPath.triple_margin he).2 hx)
    have hw' : ‖w x‖ ≤ |x.2.im|^N := by
      unfold w guard; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (D.guard_outer hc ⟨hv.1,hn⟩) _
    have h₂ : ‖w x‖*‖F x‖ ≤ Real.exp Y := ((mul_le_mul_of_nonneg_right hw' (norm_nonneg _)).trans
      (hf ⟨hv.1,h⟩)).trans (Real.exp_le_exp.mpr (by
        change T.re (prev i) x ≤ 1*X at hh; unfold Y; linarith [mul_nonneg hC hx,mul_le_mul_of_nonneg_left hh hH]))
    refine (mul_le_mul_of_nonneg_left (D.patch_norm i ε (sectionAt _ G) (sectionAt _ F) _) (norm_nonneg _)).trans ?_
    rw [mul_add]; exact add_le_add h₁ h₂
  filter_upwards [hw,ha,hd.envelope R] with x hw ha hd
  change ‖dbar (fun z => sectionAt x.1 w z * sectionAt x.1 g z) x.2‖ ≤ _
  have h₁ : DifferentiableAt ℂ (sectionAt x.1 w) x.2 := hw.1.differentiableAt
  rw [dbar_mul (h₁.restrictScalars ℝ) (ha.differentiableAt one_ne_zero),dbar_eq_zero h₁,mul_zero,add_zero,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw.2).trans hd

lemma patch_guard (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : T.Regular i k (T.core i ε) G) (hf : T.PoleRegular (prev i) k (T.rim i) F)
    (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F))
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hh : ∀ᶠ x in T.points k (T.rim i), |x.2.im|^N * ‖F x‖ ≤ Real.exp (H*T.re (prev i) x + K)) :
    T.Estimate i k (T.core i ε) (T.guard i N * T.patch i ε G F) :=
  T.guard_fringe hi he hg (hf.restrict (T.fringe_rim _ _ (TestPath.triple_margin he))) hs hH hK
    (hh.filter_mono (T.fringe_rim _ _ (TestPath.triple_margin he)))

end Hilbert16.Flags.Layout.Moving

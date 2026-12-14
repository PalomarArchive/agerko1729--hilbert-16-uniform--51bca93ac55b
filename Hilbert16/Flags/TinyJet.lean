module

public import Hilbert16.Flags.DampedDisc

@[expose] public section

/-! The derivative coefficients and the vertical Taylor
error both tend to zero at every fixed order. -/

noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.DiscEstimate
variable {g f : ℂ → ℂ} {z : ℂ} {N : ℕ} {r ε : ℝ}

structure TinyJet (g : ℂ → ℂ) (N : ℕ) (ε : ℝ) (z : ℂ) : Prop where
  analytic : AnalyticAt ℂ g (z.re:ℂ)
  coeff : ∀ j ≤ N,‖iteratedDeriv j g (z.re:ℂ)/(j.factorial:ℂ)‖ ≤ ε
  taylor : ‖g z-poly g z.re N z‖ ≤ ε*|z.im|^N

lemma TinyJet.congr (h : TinyJet g N ε z) (ha : g =ᶠ[𝓝 (z.re:ℂ)] f) (hz : g z = f z) :
    TinyJet f N ε z := by
  refine ⟨h.analytic.congr ha,fun j hj => ?_,?_⟩
  · rw [← ha.iteratedDeriv_eq]
    exact h.coeff j hj
  simp only [← hz,poly,← ha.iteratedDeriv_eq]
  exact h.taylor

lemma tiny_disc (hr : 0 < r) (hu : r ≤ 1) (he : 0 ≤ ε) (ha : AnalyticAt ℂ g (z.re:ℂ))
    (h : ∀ w ∈ closedBall (z.re:ℂ) r,ContDiffAt ℝ 1 g w ∧ (cost r)^N * ‖g w‖ ≤ ε ∧
      (cost r)^N * ‖CauchyGreen.dbar g w‖ ≤ ε*|w.im|^N)
    (hv : (cost r)^N * ‖g z‖ ≤ ε) : TinyJet g N ε z := by
  have hp := cost_one hr hu
  have hc := pow_pos (zero_lt_one.trans_le hp) N
  let M := ε/(cost r)^N
  have hm : (cost r)^N*M = ε := mul_div_cancel₀ _ hc.ne'
  have hh : Bounds g z.re r N M := by
    refine ⟨hr,hu,ha,fun w hw => (h w hw).1,fun w hw => (le_div_iff₀' hc).mpr (h w hw).2.1,?_⟩
    intro w hw
    have ht : |w.im| ≤ ‖w-(z.re:ℂ)‖ := by simpa using Complex.abs_im_le_norm (w-(z.re:ℂ))
    apply le_of_mul_le_mul_left _ hc
    rw [← mul_assoc,hm]
    exact (h w hw).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) he)
  refine ⟨ha,fun j hj => ?_,?_⟩
  · rw [← hm]
    exact (hh.coefficient hj).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hj) hh.nonneg)
  have ht := hh.all_points ((le_div_iff₀' hc).mpr hv)
  rwa [hm,vertical_norm,mul_comm] at ht

end Hilbert16.Flags.DiscEstimate

namespace Hilbert16.Flags.Layout.Moving
open DiscEstimate
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {i : Fin (n+1)} {k : ℕ} {v ε : ℝ} {F G : β × ℂ → ℂ} [m.NeBot]

theorem CenterExtension.tiny (h : T.CenterExtension i k v 0 G F) (hv : 0 < v)
    (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points (k+1) (T.core i 1),AnalyticAt ℂ (sectionAt x.1 G) (x.2.re:ℂ) →
      TinyJet (sectionAt x.1 G) N ε x.2 := by
  refine T.every.mpr ?_
  filter_upwards [T.every.mp (h.damping hv N he),T.every.mp h.germ] with x hd hg z hz hu ha
  let D := T.D x
  let g := D.logRate 0
  let r := g.radius z.re
  have hh : T.stage k x+1 ≤ z.re := by rw [T.shift] at hu;linarith
  have h₀ : T.stage k x ≤ z.re := by linarith
  have hp : -B ≤ z.re := (T.back k x).le.trans h₀
  have hc : (z.re:ℂ) ∈ D.core i 1 :=
    (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.ray_sector i hp,D.ray_margin i hp⟩
  have hs := hg _ hc h₀
  have hf := ha.congr hs.symm
  have hcost := zero_le_one.trans (cost_one (g.radius_pos hp) (g.radius_one hp))
  refine TinyJet.congr (g := sectionAt x F) ?_ hs (hg _ hz h₀).eq_of_nhds
  refine tiny_disc (g.radius_pos hp) (g.radius_one hp) he.le hf ?_ ?_
  · intro w hw
    obtain ⟨hw',hw,hb⟩ := D.divided_disc (T.back k x).le hh hw
    obtain ⟨hF,hG,hΔ⟩ := hd w hw hw'
    have hc := pow_le_pow_left₀ hcost hb N
    exact ⟨hF,(mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans hG,
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans hΔ⟩
  have hz' : z ∈ D.core 0 1 := by
    rcases (Fin.zero_le i).eq_or_lt with h|h
    · rwa [h]
    exact D.core_nested h (D.core_sector _ ⟨one_pos,le_rfl⟩ hz)
  have hb := g.disc_cost hp hp (by simpa using (g.radius_pos hp).le)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcost hb N) (norm_nonneg _)).trans (hd z hz' h₀).2.1

end Hilbert16.Flags.Layout.Moving


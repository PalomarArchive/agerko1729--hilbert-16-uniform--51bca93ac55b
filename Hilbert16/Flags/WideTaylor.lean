module

public import Hilbert16.Flags.FlankDefect

@[expose] public section

/-! Taylor control on a wide sector by a central
almost-holomorphic extension and a flank estimate. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.DiscEstimate
variable {f g : ℂ → ℂ} {ε δ : ℝ} {N : ℕ} {z : ℂ}

lemma TinyJet.error (h : TinyJet f N ε z) (he : f =ᶠ[𝓝 (z.re:ℂ)] g)
    (hd : 0 ≤ δ) (ht : ‖g z-f z‖ ≤ δ*|z.im|^N) : TinyJet g N (ε+δ) z := by
  refine ⟨h.analytic.congr he,fun k hk => ?_,?_⟩
  · rw [← he.iteratedDeriv_eq]
    exact (h.coeff k hk).trans (le_add_of_nonneg_right hd)
  simp only [poly,← he.iteratedDeriv_eq]
  rw [add_comm ε δ,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f z) _).trans (add_le_add ht h.taylor)

end Hilbert16.Flags.DiscEstimate

namespace Hilbert16.Flags.Layout.Moving
open DiscEstimate Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {i : Fin (n+1)} {k : ℕ} {v ε : ℝ} {F G : β × ℂ → ℂ} [m.NeBot]

def Traced (G : β × ℂ → ℂ) (N : ℕ) (ε : ℝ) (x : β × ℂ) :=
  AnalyticAt ℂ (sectionAt x.1 G) (x.2.re:ℂ) → TinyJet (sectionAt x.1 G) N ε x.2

lemma CenterExtension.exterior (h : T.CenterExtension i k v 0 G F) (hv : 0 < v) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points (k+1) (T.zone i),
      (T.divisionCost 0 x)^N * ‖F x‖ ≤ ε/2 → ‖G x-F x‖ ≤ ε/2*|x.2.im|^N → Traced G N ε x := by
  refine T.every.mpr ?_
  filter_upwards [T.every.mp (h.damping hv N (half_pos he)),T.every.mp h.germ] with x hd hg z hz hu hval hdiff ha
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
  rw [← add_halves ε]
  refine TinyJet.error (f := sectionAt x F) ?_ hs (half_pos he).le hdiff
  refine tiny_disc (g.radius_pos hp) (g.radius_one hp) (half_pos he).le hf ?_ ?_
  · intro w hw
    obtain ⟨hw',hw,hb⟩ := D.divided_disc (T.back k x).le hh hw
    obtain ⟨hF,hG,hΔ⟩ := hd w hw hw'
    have hc := pow_le_pow_left₀ hcost hb N
    exact ⟨hF,(mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans hG,
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans hΔ⟩
  have hb := g.disc_cost hp hp (by simpa using (g.radius_pos hp).le)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcost hb N) (norm_nonneg _)).trans hval

lemma CenterExtension.higher (h : T.CenterExtension i k v 0 G F) (hv : 0 < v)
    (hi : i ≠ 0) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points (k+1) (T.zone i),‖G x-F x‖ ≤ ε/2*|x.2.im|^N → Traced G N ε x := by
  have hl : T.points (k+1) (T.zone i) ≤ T.points k (T.core 0 1) := by
    refine T.points_le (by omega) ?_
    exact (T.here _ _).mono fun x hx => (T.D x.1).core_nested (Fin.pos_iff_ne_zero.mpr hi) ((T.D x.1).zone_sector _ hx.1)
  filter_upwards [h.exterior hv N he,(h.damping hv N (half_pos he)).filter_mono hl] with x he hd
  exact he hd.2.1

omit [m.NeBot] in
lemma division_decay {q : Filter (β × ℂ)} (hq : q ≤ T.points k (T.zone i))
    (hd : Decays q (T.re i) G) (N : ℕ) (he : 0 < ε) : ∀ᶠ x in q,(T.divisionCost i x)^N * ‖G x‖ ≤ ε := by
  obtain ⟨c,hc,C,hd⟩ := hd
  have ht := (T.division_absorbed i k N hc (div_pos he (Real.exp_pos C))).filter_mono hq
  filter_upwards [hd,ht] with x hd ht
  rw [le_div_iff₀ (Real.exp_pos _)] at ht
  rw [show C-c*T.re i x = -c*T.re i x+C by ring,Real.exp_add] at hd
  rw [mul_assoc] at ht
  exact (mul_le_mul_of_nonneg_left hd (pow_nonneg (T.division_nonneg _ _) _)).trans ht

end Hilbert16.Flags.Layout.Moving

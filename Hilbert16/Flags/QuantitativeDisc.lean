module

public import Hilbert16.Flags.WideTaylor

@[expose] public section

/-! The germ of a damped extension has a real Taylor
jet bounded by the inverse slow logarithmic scale. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.Moving
open DiscEstimate
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {i : Fin (n+1)} {k : ℕ} {v : ℝ} {F G : β × ℂ → ℂ}

lemma radius_cost {a u : ℝ} (g : Defects.Rate (Ici a)) (hu : a ≤ u) : g.val u ≤ DiscEstimate.cost (g.radius u) := by
  unfold DiscEstimate.cost Defects.Rate.radius
  rw [one_div,div_inv_eq_mul]
  nlinarith [g.large _ hu,penalty_nonneg]

private lemma drop_power {r t V E M : ℝ} {N : ℕ} (hr : 0 < r) (ht : r ≤ t) (hv : t ≤ V)
    (hm : 0 ≤ M) (h : V^(N+1)*M ≤ E) : t^N*M ≤ r⁻¹*E := by
  rw [inv_mul_eq_div,le_div_iff₀ hr]
  calc
    t^N*M*r ≤ t^N*M*t := mul_le_mul_of_nonneg_left ht (mul_nonneg (pow_nonneg (hr.le.trans ht) _) hm)
    _ = t^(N+1)*M := by rw [pow_succ];ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr.le.trans ht) hv _) hm).trans h

theorem CenterExtension.precision [m.NeBot] (h : T.CenterExtension i k v 0 G F) (hv : 0 < v) (N : ℕ) :
    ∀ᶠ x in m,∀ u : ℝ,T.stage (k+1) x ≤ u → AnalyticAt ℂ (sectionAt x G) (u:ℂ) →
      TinyJet (sectionAt x G) N (T.val 0 (x,u))⁻¹ (u:ℂ) := by
  filter_upwards [T.every.mp (h.damping hv (N+1) one_pos),T.every.mp h.germ] with x hd hg u hu ha
  let D := T.D x
  let g := D.logRate 0
  let r := g.radius u
  have hh : T.stage k x+1 ≤ u := by rw [T.shift] at hu;linarith
  have h₀ : T.stage k x ≤ u := by linarith
  have hp : -B ≤ u := (T.back k x).le.trans h₀
  have hc : (u:ℂ) ∈ D.core i 1 :=
    (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.ray_sector i hp,D.ray_margin i hp⟩
  have hs := hg _ hc h₀
  have hf := ha.congr hs.symm
  let a := g.val u
  have he : 0 < a := g.pos hp
  have hw (w : ℂ) (hw : w ∈ closedBall (u:ℂ) r) :
      ContDiffAt ℝ 1 (sectionAt x F) w ∧ (DiscEstimate.cost r)^N * ‖F (x,w)‖ ≤ a⁻¹ ∧
      (DiscEstimate.cost r)^N * ‖delta F (x,w)‖ ≤ a⁻¹*|w.im|^N := by
    have hw' : |w.im| ≤ 1 := by
      have hb := (Complex.abs_im_le_norm (w-(u:ℂ))).trans (show ‖w-(u:ℂ)‖ ≤ r by simpa [dist_eq_norm] using hw)
      simpa using hb.trans (g.radius_one hp)
    obtain ⟨ht,hw,hb⟩ := D.divided_disc (T.back k x).le hh hw
    obtain ⟨hF,hG,hΔ⟩ := hd w hw ht
    have hcost : a ≤ DiscEstimate.cost r := radius_cost g hp
    refine ⟨hF,?_,drop_power he hcost hb (norm_nonneg _) ?_⟩
    · simpa only [mul_one] using drop_power he hcost hb (norm_nonneg _) hG
    exact hΔ.trans (by rw [one_mul,pow_succ];exact mul_le_of_le_one_right (by positivity) hw')
  refine TinyJet.congr (g:=sectionAt x F) ?_ hs hs.eq_of_nhds
  exact tiny_disc (g.radius_pos hp) (g.radius_one hp) (inv_nonneg.mpr he.le) hf hw
      (hw _ (mem_closedBall_self (g.radius_pos hp).le)).2.1

end Hilbert16.Flags.Layout.Moving


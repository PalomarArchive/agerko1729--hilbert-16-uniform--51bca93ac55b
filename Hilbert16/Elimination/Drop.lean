module

public import Hilbert16.Elimination.Centred

@[expose] public section

/-!
# Multiplicity drop after a lifted rescaling (§8.89, step 5)

The rescaled point can have a different parameter and width
for every trial input. One needs the same limiting coefficient
ratios in the whole transverse germ. Values at only the hits
would not imply the drop.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Contact
variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} {l : Filter P} {s : Filter ι} {f : P × ℝ → ℝ}
  {t : ℝ} {m : ℕ} (C : Contact l f t m)

/-- Evaluation by the inverse coordinate map. -/
def divided (p : P) (r u : ℝ) := f (C.chart.restore (p,r*u)) / r^m

theorem divided_limit {p : ι → P} {r u : ι → ℝ} {v : ℝ} {c : ℕ → ℝ}
    (hp : Tendsto p s l) (hr : Tendsto r s (𝓝 0)) (hn : ∀ᶠ i in s, r i ≠ 0)
    (hu : Tendsto u s (𝓝 v))
    (hc : ∀ j < m-1, Tendsto (fun i => quotients m (C.coeff (p i)) (r i) j) s (𝓝 (c j))) :
    Tendsto (fun i => C.divided (p i) (r i) (u i)) s (𝓝 ((leading m C.g c).eval v)) := by
  have h₁ : Tendsto (fun i => r i * u i) s (𝓝 0) := by simpa only [zero_mul] using hr.mul hu
  have h₂ := hp.prodMk h₁
  let D := C.along hp (C.chart.limit.comp h₂)
  have he : Tendsto (fun i => D.w i / r i) s (𝓝 v) := by
    refine hu.congr' ?_
    filter_upwards [hn,h₂.eventually C.chart.large] with i hi hj
    change u i = vertical f (m-1) (C.chart.restore (p i,r i*u i)) / r i
    rw [C.chart.apply_restore hj,mul_div_cancel_left₀ _ hi]
  exact D.rescale hc he

/-- Germ identification by a common limiting polynomial on the
transverse line. No differentiation of the error is needed. -/
theorem order_drop [s.NeBot] {p : ℝ → ι → P} {r : ℝ → ι → ℝ} {c : ℕ → ℝ}
    {G : ℝ → ℝ} {u κ : ℝ} (hk : 0 < κ)
    (hH : ∀ᶠ i in s, κ ≤ C.H (p u i) / (r u i)^(2*m.factorial))
    (h : ∀ᶠ v in 𝓝 u, Tendsto (p v) s l ∧ Tendsto (r v) s (𝓝 0) ∧
      (∀ᶠ i in s, r v i ≠ 0) ∧
      (∀ j < m-1, Tendsto (fun i => quotients m (C.coeff (p v i)) (r v i) j) s (𝓝 (c j))) ∧
      Tendsto (fun i => C.divided (p v i) (r v i) v) s (𝓝 (G v))) :
    analyticOrderAt G u < (m : ℕ∞) := by
  have hc := survives h.self_of_nhds.2.2.2.1 hk hH
  have he : G =ᶠ[𝓝 u] fun v => (leading m C.g c).eval v := by
    filter_upwards [h] with v hv
    exact tendsto_nhds_unique hv.2.2.2.2
      (C.divided_limit hv.1 hv.2.1 hv.2.2.1 tendsto_const_nhds hv.2.2.2.1)
  rw [analyticOrderAt_congr he]
  exact leading_order C.nonzero hc u

/-- A lower mass bound, upper mass bound and convergent vertical
limits suffice if the chart is a product over the centre. -/
theorem product_drop {p : ℕ → P} {r : ℕ → ℝ} {G : ℝ → ℝ} {u κ B : ℝ}
    (hp : Tendsto p atTop l) (hr : Tendsto r atTop (𝓝 0)) (hk : 0 < κ)
    (hH : ∀ᶠ i in atTop, κ ≤ C.H (p i) / (r i)^(2*m.factorial) ∧
      C.H (p i) / (r i)^(2*m.factorial) ≤ B)
    (h : ∀ᶠ v in 𝓝 u, Tendsto (fun i => C.divided (p i) (r i) v) atTop (𝓝 (G v))) :
    analyticOrderAt G u < (m : ℕ∞) := by
  obtain ⟨φ,c,hi,hc⟩ := quotients_subseq (hH.mono fun _ h => h.2)
  have hm := hi.tendsto_atTop
  have ha := hm.eventually (hH.mono fun _ h => h.1)
  have hn : ∀ᶠ i in atTop, r (φ i) ≠ 0 := by
    filter_upwards [ha] with i hh he
    rw [he,zero_pow (by positivity),div_zero] at hh
    exact hk.not_ge hh
  apply C.order_drop (p := fun _ => p ∘ φ) (r := fun _ => r ∘ φ) (c := c) hk ha
  exact h.mono fun _ hv => ⟨hp.comp hm,hr.comp hm,hn,hc,hv.comp hm⟩

end Hilbert16.Elimination.Contact

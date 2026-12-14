module

public import Hilbert16.Flags.ContactFamily
public import Hilbert16.Flags.StreamTaylor

@[expose] public section

/-! The predictor may keep the independent analytic
variables exact. Only a fixed disc bound is required
for the interpolation error. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
namespace Deck
variable {φ ψ ξ : ℂ → ι → ℂ} {z : ℂ} {a : ℝ} {d k : ℕ}


variable {K r : ℝ}

theorem predict_bound (hp : 0 < r) (hu : r ≤ 1) (hK : 0 ≤ K)
    (h : ∀ w ∈ Metric.closedBall (z.re:ℂ) r,AnalyticAt ℂ φ w ∧ ‖φ w‖ ≤ K)
    (hr : ∀ᶠ t : ℝ in 𝓝 z.re,lift (retract (φ t)) = φ t)
    (hi : |z.im| ≤ r) (d : ℕ) : ‖φ z-predict d φ z‖ ≤ (DiscEstimate.cost r)^(d+3)*K*|z.im|^(d+3) := by
  let Q := request d φ z (φ z)
  have ha := (h _ (Metric.mem_closedBall_self hp.le)).1
  have hc := Q.close_bounds (φ:=φ) hp hu hK hr.self_of_nhds.symm (fun j => (living_jet ha hr _).symm) rfl h hi
  change ‖φ z-(ask d φ z).taylor‖ ≤ _ at hc
  rwa [ask_exact _ _ _ ha hr] at hc

theorem SeamJets.seeded {κ : Type} {e : Filter κ} {g : β→ℂ→ι→ℂ} {u : κ→β} {q : κ→ℂ}
    (h : SeamJets m B y g) (hu : Tendsto (fun x => (u x,q x)) e (late m B)) (d : ℕ) :
    Seeded e y d (g ∘ u) q (fun x => predict d (g (u x)) (q x)) := by
  refine ⟨hu.eventually h.regular,h.limit.comp hu,fun k hk _ => (h.jets k hk).comp hu,late.height.comp hu,0,?_⟩
  exact .of_forall fun _ => by simp

theorem SeamJets.exact_seed {κ : Type} {e : Filter κ} {g : β→ℂ→ι→ℂ}
    {u : κ→β} {q : κ→ℂ} {a : κ→ℂ→ι→ℂ}
    (h : SeamJets m B y g) (hu : Tendsto (fun x => (u x,q x)) e (late m B))
    (hp : 0 < r) (hr : r ≤ 1) (hk : 0 ≤ K)
    (ha : ∀ᶠ x in e,∀ w ∈ Metric.closedBall ((q x).re:ℂ) r,AnalyticAt ℂ (a x) w ∧ ‖a x w‖ ≤ K)
    (hg : ∀ᶠ x in e,∀ᶠ t : ℝ in 𝓝 (q x).re,lift (retract (a x t)) = a x t)
    (d : ℕ) : Seeded e y d (g ∘ u) q (fun x => predictFrom d (g (u x)) (a x) (q x)) := by
  apply (h.seeded hu d).move (C:=(DiscEstimate.cost r)^(d+3)*K)
  have ht := (late.height.comp hu).abs
  rw [abs_zero] at ht
  filter_upwards [ha,hg,ht.eventually_le_const hp] with x ha hg ht
  rw [show predictFrom d (g (u x)) (a x) (q x)-predict d (g (u x)) (q x) =
    a x (q x)-predict d (a x) (q x) by unfold predictFrom;abel]
  exact predict_bound hp hr hk ha hg ht d

end Deck

end Hilbert16.Flags.Layout

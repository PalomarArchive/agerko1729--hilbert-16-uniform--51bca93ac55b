module

public import Hilbert16.Flags.Intrinsic.DeckArrival

@[expose] public section

/-! The margin at the terminal slot is independent of the
ordinary direction. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {r : Option ℝ} {T : L.Moving m A B U p r}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι} {a : α}
  {b : (ι→ℂ) → (ι→ℂ)} {Z : ℕ → β × ℂ → Point n (ι→ℂ)} {k : ℕ}
local notation "m₀" => T.points 0 (T.zone 0)
attribute [local irreducible] Moving.points sampleBorder
variable (h : Arrival T bg y P a b Z k)
include h

lemma Arrival.margin (ha : ∀ᶠ x in m,T.a x = a) : Tendsto (h.target.margin 0) (T.flank 0 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  refine ⟨ε,he,?_⟩
  filter_upwards [(T.anchor _ _).eventually ha,T.here 0 (T.zone 0)] with x hx ht hu
  have hb := (T.D x.1).zone_sector 0 ht.1
  have hv : 0 ≤ (T.D x.1).margin 0 x.2 :=
    mul_nonneg ((T.D x.1).rate_pos _ hb.1).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hb.2.2))
  change dist (h.target.margin 0 x) 0 < ε
  rw [TargetFamily.margin,h.anchor,h.place]
  change dist (L.rate a _ 0 x.2.re*Real.cos (L.path a _ 0 x.2).im) 0 < ε
  simp only [← hx,
    L.free_path_independent _ (h.target.background x) (T.b x.1) _ L.zero_free]
  rw [L.zero_rate_eq _ (h.target.background x) (T.b x.1)]
  change dist ((T.D x.1).margin 0 x.2) 0 < ε
  rwa [dist_zero_right,Real.norm_of_nonneg hv]

lemma Arrival.ground (ha : ∀ᶠ x in m,T.a x = a) :
    ∀ᶠ x in m₀,(Z 0 x).1 0 = T.Z 0 x := by
  rw [h.bottom]
  filter_upwards [(T.anchor _ _).eventually ha] with x hx
  change Complex.exp (L.jointPath a bg 0 _) = Complex.exp (L.path (T.a x.1) (T.b x.1) 0 x.2)
  rw [hx,L.jointPath_free L.zero_free (T.b x.1)]
  rfl

lemma Arrival.endpoints {J : Set (ι→ℂ)} (hb : AnalyticAt ℂ b (lift y))
    (hj : b ⁻¹' J ∈ 𝓝 (lift y)) : ∃ K ⊆ J,T.Endpoints Z K := by
  obtain ⟨q,hq,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hj hb.eventually_analyticAt)
  refine ⟨b '' Metric.closedBall (lift y) q,image_subset_iff.mpr fun _ hx => (hu hx).1,
    (isCompact_closedBall _ _).image_of_continuousOn (fun _ hx => (hu hx).2.continuousAt.continuousWithinAt),?_⟩
  rw [h.bottom]
  exact (h.near.eventually (Metric.closedBall_mem_nhds _ hq)).mono fun _ hx => ⟨_,hx,rfl⟩

end Hilbert16.Flags.RealProfile

module

public import Hilbert16.Flags.Variations.OrdinarySection
public import Hilbert16.Flags.ProfileCapture

@[expose] public section

/-! Capture radius for all terminal trials near a single
ordinary centre, uniformly over all flag variables. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {P : Profile n ι} {v w y : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

theorem OrdinaryReady.near (h : P.OrdinaryReady y) :
    ∀ᶠ a in 𝓝 y,P.Root L bg 0 (0,a) (P.ordinary L bg a) :=
  ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually (h.section (x:=(0,y))).1.near)

theorem OrdinaryReady.unique_radius (h : P.OrdinaryReady y) :
    ∃ r > 0,∀ᶠ a in 𝓝 y,∀ b,‖b-a‖ ≤ r → P.Root L bg 0 (0,a) b → b = P.ordinary L bg a := by
  have hg := (h.section (x:=(0,y)) (L:=L) (bg:=bg)).1.graph
  obtain ⟨A,hA,B,hB,he⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨r/2,half_pos hr,?_⟩
  have ha : ∀ᶠ a in 𝓝 y,((0,a) : X) ∈ A :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hA
  filter_upwards [ha,Metric.ball_mem_nhds y (half_pos hr)] with a ha hb b hd he'
  refine (he (a:=((0,a),b)) ⟨ha,hB ?_⟩).mp he'
  change dist a y < r/2 at hb
  change dist b y < r
  rw [← dist_eq_norm] at hd
  linarith [dist_triangle b a y]

theorem OrdinaryReady.capture (h : P.OrdinaryReady y) :
    ∃ r > 0,∀ᶠ a in 𝓝 y,∀ x : X,x.2 = a →
      P.Capture L bg 0 x r ∧ AnalyticAt ℂ (P.restore L bg 0) x ∧ ‖P.restore L bg 0 x - x.2‖ < r := by
  obtain ⟨r,hr,hg⟩ := h.unique_radius (L:=L) (bg:=bg)
  have ha := h.analytic (L:=L) (bg:=bg)
  have hd : ∀ᶠ a in 𝓝 y,‖P.ordinary L bg a - a‖ < r := by
    apply (ha.continuousAt.sub continuousAt_id).norm.tendsto.eventually_lt_const
    simpa [h.value] using hr
  have hf : P.restore L bg 0 = P.ordinary L bg ∘ Prod.snd := funext h.restore_eq
  refine ⟨r,hr,?_⟩
  filter_upwards [ha.eventually_analyticAt,hd,eventually_eventually_nhds.mpr hg,
    eventually_eventually_nhds.mpr (h.near (L:=L) (bg:=bg))] with a ha hd hu hh x hx
  subst a
  have hs : AnalyticAt ℂ (P.restore L bg 0) x := by rw [hf];exact ha.comp analyticAt_snd
  refine ⟨⟨hs.continuousAt,?_,?_⟩,hs,by rwa [h.restore_eq]⟩
  · filter_upwards [continuousAt_snd.tendsto.eventually hh] with t ht
    rw [h.restore_eq,h.root_iff];exact ht
  filter_upwards [continuousAt_snd.tendsto.eventually hu] with t ht b hb he
  rw [h.restore_eq];exact ht b hb ((h.root_iff _ _).mp he)

end Hilbert16.Flags.Layout.Profile

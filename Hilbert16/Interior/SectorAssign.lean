module

public import Hilbert16.Interior.SectorTrack

@[expose] public section

/-! # Assigning analytic parameters on a compact disc -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

open Function Metric
variable {X : Type} {S : Set X} {q : ℕ} {hq : q ≤ n+1} {a : Filter (Point n Y)}
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {W : Point n Y → ℂ} {g h : Y → ℂ}

variable [CompleteSpace Y] [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
variable {P}
omit [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] in
theorem mean_congr (M : C(S,ℂ) →L[ℂ] ℂ) {f g : X → ℂ} (h : EqOn f g S) :
    CompactJet.mean M f = CompactJet.mean M g := by
  have he : (fun t : S => f t) = (fun t : S => g t) := funext fun t => h t.property
  unfold CompactJet.mean CompactJet.pool ODE.substitute
  simp only [Function.comp_def,ContinuousMap.coe_mk,he]

theorem Track.pull (h : P.Track a V hq g) {e : X → Y} (he : AnalyticOnNhd ℂ e S) (hm : MapsTo e S J)
    {a' : Filter (Point n X)} (ht : Tendsto (Prod.map id e) a' a) :
    (P.pull e S).Track a' (V ∘ Prod.map id e) hq (g ∘ e) :=
  ⟨_,h.choose_spec.1.pull he hm,ht.eventually h.choose_spec.2⟩

omit [IsScalarTower ℝ ℂ X] in
theorem Track.mean [CompactSpace S] [Nonempty S] (M : C(S,ℂ) →L[ℂ] ℂ)
    {F : Point n (Y × X) → ℂ} {f' : Y × X → ℂ}
    (hf : (P.over S).Track (thicken a S) F hq f') :
    P.Track a (Tree.meanRow M F) hq (fun y => CompactJet.mean M (fun z => f' (y,z))) := by
  refine ⟨_,hf.choose_spec.1.average M,?_⟩
  filter_upwards [thicken_iff.mp hf.choose_spec.2] with w hw
  exact mean_congr M hw

variable {b : ℂ} {R : ℝ} {F : Point n (Y × ℂ) → ℂ} {f' : Y × ℂ → ℂ}
def assign (F : Point n (Y × ℂ) → ℂ) (W : Point n Y → ℂ) (w : Point n Y) := F (attach w (W w))

theorem Track.assign (hr : 0 < R) (hV : P.Track a V hq g)
    (hf : (P.over (sphere b R)).Track (thicken a (sphere b R)) F hq f')
    (hφ : AnalyticOnNhd ℂ f' (J ×ˢ closedBall b R)) (hb : MapsTo g J (ball b R))
    (ht : ∀ᶠ w in a, w.2 ∈ J ∧ V w ∈ ball b R ∧ AnalyticOnNhd ℂ (F ∘ attach w) (closedBall b R)) :
    P.Track a (Canvas.assign F V) hq (fun y => f' (y,g y)) := by
  obtain ⟨U,hU,hu⟩ := hV
  obtain ⟨G,hG,hh⟩ := hf
  have h := Normal.sample hr hU hG (fun _ hy => hb hy)
  have hk : AnalyticOnNhd ℂ (fun y => f' (y,g y)) J := fun y hy =>
    (hφ (y,g y) ⟨hy,ball_subset_closedBall (hb hy)⟩).comp_of_eq (analyticAt_id.prod (hU.analytic _ hy)) rfl
  refine ⟨_,h.adjust hk,?_⟩
  filter_upwards [ht,thicken_iff.mp hh,hu] with w hw hh hu
  have he : sample (b:=b) hr (fun t => f' (w.2,t)) (g w.2) = f' (w.2,g w.2) :=
    sample_eq hr (fun t ht => (hφ (w.2,t) ⟨hw.1,ht⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) (hb hw.1)
  have hs : sampled (b:=b) hr G U w = sample (b:=b) hr (F ∘ attach w) (V w) := by
    unfold sampled sample
    rw [hu]
    exact mean_congr _ (fun t ht => congrArg ((t-V w)⁻¹ * ·) (hh t ht))
  change sampled (b:=b) hr G U w + (f' (w.2,g w.2) - sample (b:=b) hr _ _) = _
  rw [he,sub_self,add_zero,hs]
  exact sample_eq hr hw.2.2 hw.2.1

end Canvas
end Hilbert16.Flags.Layout

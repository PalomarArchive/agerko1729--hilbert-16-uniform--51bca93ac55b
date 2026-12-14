module

public import Hilbert16.Flags.CenterTrace

@[expose] public section

/-! Vertical jets of the actual analytic tree representative
remain controlled on every active uncharged prefix. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer DiscEstimate
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)}
  {y : Y} {F : Point n Y → ℂ} {g : Y → ℂ}

def SpanJets (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : Y) (D : Tree n Y (n+1)) : Prop :=
  ∃ J ∈ 𝓝 y,∃ s,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,∀ ε > 0,∀ᶠ x in T.points s (T.active i δ),
        TinySpan (Moving.sectionAt x.1 (T.eval ord D.root - D.centerValue ∘ ord))
          (T.eval ord (D.centerRow i) x - D.centerValue (ord x)) N ε x.2

theorem Development.span_jets [IsScalarTower ℝ ℂ Y] [ProperSpace Y] (h : L.Development bg J D) (hc : D.Cleared J 0)
    (hj : J ∈ 𝓝 y) : L.SpanJets bg y D := by
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hj
  let K := closedBall y r
  let E := D.eraseAt le_rfl 0
  have hK := h.restrict hh
  have hE : L.Development bg K E := hK.plus (Development.atom _ ((hK.legal.analytic_array _).neg))
  have h₀ : EqOn E.centerValue 0 K := by rw [Tree.center_array,Tree.eraseAt_coeff];exact fun _ _ => rfl
  have hv : E.Cleared K 0 := (hc.mono hh).erase le_rfl
  obtain ⟨k,hk⟩ := hE.center_trace hv h₀ (isCompact_closedBall _ _)
  obtain ⟨d,hd⟩ := hE.tests
  let s := k+d+1
  refine ⟨K,closedBall_mem_nhds _ hr,s,?_⟩
  filter_upwards [hk,hd] with A hk hd β m _ B U p T ord O hi i
  filter_upwards [hk T hi i] with δ hF N ε he
  have hF := hF N ε he
  have hg := (hd T hi).hol
  rw [T.delay_points,add_zero] at hg
  have hu := T.core_zone (Fin.last n) d ⟨one_pos,le_rfl⟩
  have hw := hu.trans (T.later (Nat.zero_le d))
  have hZ := eventually_all.mpr fun j => (T.Z_hol (Fin.le_last j) 0).filter_mono (T.sectors 0 _)
  have hb := hi.band.higher (Fin.zero_le (Fin.last n))
  have ha : ∀ᶠ x in T.points d (T.core (Fin.last n) 1),AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord E.root)) x.2 := by
    filter_upwards [hg.filter_mono hu,hZ.filter_mono hw,hb.hol.filter_mono hw] with x ha hz ho
    exact ha.comp_of_eq ((AnalyticAt.pi hz).prod ho) rfl
  have ht : T.eval ord E.root = T.eval ord D.root-D.centerValue ∘ ord := by
    rw [show E.root = _ from Tree.erase_zero_root D le_rfl];rfl
  have ht' : T.eval ord (E.centerRow i) = T.eval ord (D.centerRow i)-D.centerValue ∘ ord := by
    rw [show E = _ from rfl,Tree.erase_centerRow];rfl
  rw [ht'] at hF
  rw [← ht]
  filter_upwards [hF.filter_mono (T.later (show k ≤ s by unfold s;omega)),Moving.at_ray ha (show d < s by unfold s;omega)]
    with x hF ha
  exact hF ha.self_of_nhds

end Hilbert16.Flags.Layout




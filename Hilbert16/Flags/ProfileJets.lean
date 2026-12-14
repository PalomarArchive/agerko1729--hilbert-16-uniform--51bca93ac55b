module

public import Hilbert16.Flags.TinyJet
public import Hilbert16.Flags.SweptCore

@[expose] public section

/-! Staged estimates for vertical jets of a signed
expression relative to its ordinary analytic profile. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer DiscEstimate
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}

namespace Moving
variable {i : Fin (n+1)} {k s : ℕ} {G F : β × ℂ → ℂ}

lemma at_center {P : β × ℂ → Prop} (h : ∀ᶠ x in T.points k (T.core i 1),P x) (hk : k < s) :
    ∀ᶠ x in T.points s (T.core i 1),∀ᶠ w in 𝓝 (x.2.re:ℂ),P (x.1,w) := by
  refine T.every.mpr ?_
  filter_upwards [T.every.mp h] with x hx z hz hs
  have hv := (T.stage_mono (show k+1 ≤ s by omega) _).trans hs
  rw [T.shift] at hv
  have hp : -B ≤ z.re := (T.back _ _).le.trans hs
  filter_upwards [closedBall_mem_nhds (z.re:ℂ) (((T.D x).logRate i).radius_pos hp)] with w hw
  obtain ⟨hw,hh,_⟩ := (T.D x).divided_disc (T.back k x).le (by linarith) hw
  exact hx w hh hw

lemma transfer_jet {N : ℕ} {ε : ℝ}
    (he : G =ᶠ[T.points k (T.core i 1)] F) (hk : k < s)
    (h : ∀ᶠ x in T.points s (T.core i 1),TinyJet (sectionAt x.1 G) N ε x.2) :
    ∀ᶠ x in T.points s (T.core i 1),TinyJet (sectionAt x.1 F) N ε x.2 := by
  filter_upwards [h,at_center he hk,he.filter_mono (T.later hk.le)] with x h hh he
  exact h.congr hh he

end Moving

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)}
  {y : Y} {F : Point n Y → ℂ} {g : Y → ℂ}

def ProfileJets (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : Y)
    (F : Point n Y → ℂ) (g : Y → ℂ) : Prop :=
  ∃ J ∈ 𝓝 y,∃ s,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∀ N : ℕ,∀ ε > 0,∀ᶠ x in T.points s (T.core (Fin.last n) 1),
        TinyJet (Moving.sectionAt x.1 (T.eval ord F - g ∘ ord)) N ε x.2

theorem Development.profile_jets (h : L.Development bg J D) (hc : D.Cleared J 0)
    (hj : J ∈ 𝓝 y) (hv : D.root =ᶠ[L.interiorFilter bg y] F) :
    L.ProfileJets bg y F D.centerValue := by
  obtain ⟨v,hv',k,d,hd⟩ := h.tree.extend_center hc
  obtain ⟨e,he⟩ := h.tests
  obtain ⟨O,ho,t,ht⟩ := hv
  let s := k+d+e+t+1
  refine ⟨J ∩ O,inter_mem hj ho,s,?_⟩
  filter_upwards [hd,he,ht] with A hd he ht β m _ B U p T ord K hi N ε hε
  have hj := hi.mono inter_subset_left
  obtain ⟨G,hG⟩ := hd T hj
  have hF := hG.tiny hv' N hε
  rw [T.delay_points] at hF
  have hg := (he T hj).hol
  rw [T.delay_points,add_zero] at hg
  have hr : ∀ᶠ x in T.points e (T.core (Fin.last n) 1),
      AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord D.root - D.centerValue ∘ ord)) x.2 := by
    have hu := T.core_zone (Fin.last n) e ⟨one_pos,le_rfl⟩
    have hw := hu.trans (T.later (Nat.zero_le e))
    have hZ := eventually_all.mpr fun j => (T.Z_hol (Fin.le_last j) 0).filter_mono (T.sectors 0 _)
    have hb := hi.band.higher (Fin.zero_le (Fin.last n))
    have hA : AnalyticOnNhd ℂ D.centerValue J := Tree.center_array D ▸ h.legal.analytic_array _
    filter_upwards [hg.filter_mono hu,hZ.filter_mono hw,hb.hol.filter_mono hw,hb.mem.filter_mono hw] with x ha hz ho hm
    exact (ha.comp_of_eq ((AnalyticAt.pi hz).prod ho) rfl).sub ((hA _ (hj.subset hm)).comp_of_eq ho rfl)
  have hh : T.eval ord D.root =ᶠ[T.points t (T.core (Fin.last n) 1)] T.eval ord F := ht T (hi.mono inter_subset_right)
  refine Moving.transfer_jet (hh.sub .rfl) (by unfold s;omega) ?_
  filter_upwards [hF.filter_mono (T.later (show k+(d+1) ≤ s by unfold s;omega)),
    Moving.at_center hr (show e < s by unfold s;omega)] with x hF hr
  exact hF hr.self_of_nhds

end Hilbert16.Flags.Layout


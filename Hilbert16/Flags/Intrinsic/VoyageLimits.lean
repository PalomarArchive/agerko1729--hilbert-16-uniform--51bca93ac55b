module

public import Hilbert16.Flags.Intrinsic.Readiness
public import Hilbert16.Flags.SeamTestsProfile

@[expose] public section

/-! The sampling buffer can be chosen after the finite
trim cost of the tree is known. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q k : ℕ}
    {L : Layout f l n} {A B U p : ℝ} {r : Option ℝ} {T : L.Moving m A B U p r}
    {X : ℕ → β × ℂ → Point n Y} {W : Fin (n+1) → β × ℂ → ℂ}
    {D : Tree n Y q} {b : q ≤ n+1}

lemma EdgeDecay.error (h : T.EdgeDecay W X k D b) (hp : T.SidePhase W) : T.EdgeError W X k D b := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨h.1.tendsto (hp.large _ _),ih h.2⟩

end Hilbert16.Flags.Layout.Moving

namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
attribute [local irreducible] Moving.points sampleBorder
local notation "Y" => (ι→ℂ)
local notation "b" => P.ordinary L bg
local notation "G" => rawGate L bg y P g b
local notation "R" => rawTriple L bg y P g b

variable [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)}
    (h : Readiness L bg y P g M) {t : PanelGate l}
local notation "c" => D.centerValue (lift y)
include h

theorem Readiness.moving_limits (hc : D.Cleared J 0) (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (hh : ContinuousAt D.centerValue (lift y)) (hf : ((R).register t).panel.Fits J D) :
    ∀ᶠ u in atTop,∀ F ∈ (G).samples u,F.D.Coverage bg F.B F.A F.p c D le_rfl := by
  have hm := ((R).pair t).fits hf
  have hv (B p : ℝ) (hp : 2 ≤ p) : ∀ᶠ A in atTop,∀ᶠ d : ℕ in atTop,∀ᶠ k : ℕ in atTop,
      ∀ {β : Type} {m : Filter β} [m.NeBot] {a : β→α} (ha : Tendsto a m l) {φ : β→ℂ→Y},
        (∀ B',Pilot m B' y φ) → (restored P L bg a ha d k (state g a φ) φ).Coverage bg B A p c D le_rfl := by
    let H := back B D
    have hB : B ≤ H+2 := by unfold H back;have := Nat.cast_nonneg (α:=ℝ) (2*D.trimCost+1);linarith
    obtain ⟨N,hN⟩ := exists_nat_gt (p+1+1+1)
    have hq : 2 ≤ p+1 := by linarith
    have hU : 2 ≤ p+1+1 := by linarith
    filter_upwards [h.accepts (q:=p+1) t hU (le_add_of_nonneg_right (a:=H) two_pos.le)
      (lt_add_one _) hN.le,EdgeTest.eventually h.context hU hm H] with A hA hE
    filter_upwards [hA,eventually_ge_atTop N] with d hd hNd
    filter_upwards [hd] with k hk β m hM a ha φ hφ
    obtain ⟨ht,hx⟩ := hk ha hφ
    have hj' := ((h.carrier (H+2)).fromPilot (hφ (H+2)) ha).2 (d+2)
    obtain ⟨ε,T,hT,hw⟩ := hx.voyage le_rfl hq (lt_add_one _) (lt_add_one _) hj' (lt_add_one (-H))
    have he := hE T (ha.congr' ((seam_anchors hw.site).mono fun _ hx => hx.symm)) hw.outward
    have hz := (hφ (H+2)).end_limit (L:=L) (bg:=bg) (a:=a) (h.ready.analytic (L:=L) (bg:=bg))
    rw [h.ready.value] at hz
    exact hw.bounds.coverage_of_traversal hw.site ht hB hw.back hp (lt_add_one _)
      ((by linarith : p ≤ (N:ℝ)).trans (Nat.cast_le.mpr hNd)) hc
      (hw.traversal hm (hφ _) h.ready.analytic hj) hw.side (he.error hw.side)
      (hh.tendsto.comp (hz.mono_left (hw.site.late hw.back)))
      (.of_forall fun x => (T.stage_mono (Nat.le_succ _) x).trans (back_stage le_rfl hT x))
  filter_upwards [PanelGate.gate_of_late (l:=l) hv] with u hu F hF
  obtain ⟨k,⟨φ,hM,hφ,he,_⟩,ha⟩ := hF
  rw [he]
  exact hu _ _ _ _ _ F.H.low ha _ hφ

end Hilbert16.Flags.RealProfile

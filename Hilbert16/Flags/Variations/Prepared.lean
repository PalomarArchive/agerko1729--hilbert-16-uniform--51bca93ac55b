module

public import Hilbert16.Flags.Variations.Gradient
public import Hilbert16.Flags.Variations.Trial
public import Hilbert16.Flags.Variations.Tip

@[expose] public section

/-! Disc estimates on a fixed testing family give the two
inputs needed for differentiated transitions and Taylor trials. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Implicit Transfer Complexify Response TrialSegment
open scoped Classical
variable {α ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n q : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {y : ι → ℝ} {C : L.Register bg y} {J : Set (ι → ℂ)} {T : GraphTangent n ι}
    {p : Junction n (ι → ℂ)} {l : Filter (p.ι × ℂ)} {γ : p.ι → ℂ → Point n (ι → ℂ)}
    {place : p.ι × ℂ → ℂ} {H : Site L i (uncurry γ) place l} {F : Point n (ι → ℂ) → ℂ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "W" => p.phase ∘ Prod.fst

namespace GraphTangent

def OnDisc (T : GraphTangent n ι) (C : L.Register bg y) (p : Junction n Y)
    {l : Filter (p.ι × ℂ)} {γ : p.ι → ℂ → X} {place : p.ι × ℂ → ℂ}
    (H : Site L i (uncurry γ) place l) : Prop :=
  (∀ d ∈ ({1,Complex.I} : Set ℂ),Following H bg (lift y) (p.phase ∘ Prod.fst) (fun _ => d) T d) ∧
  ∀ F ∈ C.panel.fields (i.val+1),∃ S,samples L i (uncurry γ) place bg F S l

theorem OnDisc.actions (h : T.OnDisc C p H) (ht : T.Regular L bg C J) :
    DiscActions l p.phase γ (T.sense L bg (i.val+1)) (C.panel.fields (i.val+1)) := by
  have hv := h.1 1 (by simp)
  refine ⟨fun F hF => stable (fun k => Panels.uncharged_fields _ _ _ (ht.2 _ i.is_le k)) hF,?_,?_⟩
  · intro F hF
    obtain ⟨S,hs⟩ := h.2 F hF
    exact ⟨hv.smooth hs,fun d hd a => (h.1 d hd).defect hs a⟩
  intro F hF
  obtain ⟨S,hs⟩ := h.2 F hF
  obtain ⟨b,_,hb⟩ := growth_rate hv.large (hv.grows hs)
  exact ⟨b,hb⟩

theorem OnDisc.trial (h : T.OnDisc C p H) (ht : T.Regular L bg C J)
    (hc : CostsLess l H.masks.V (Complex.re ∘ W)) :
    C.panel.DiscTrial J (i.val+1) (T.sense L bg) p l γ := by
  refine ⟨h.actions ht,?_⟩
  intro F hF
  obtain ⟨S,hs⟩ := h.2 F hF
  exact (h.1 1 (by simp)).slow hs hc

theorem tip_trial (h : ∀ d ∈ ({1,Complex.I} : Set ℂ),TipFollowing l γ (lift y) (fun _ => d) T d)
    (ht : AnalyticOnNhd ℂ T.tip J) (hy : lift y ∈ J) (hl : Tendsto Prod.fst l p.l) :
    C.panel.DiscTrial J 0 (T.sense L bg) p l γ := by
  have hv := h 1 (by simp)
  have hs : ∀ F ∈ C.panel.trialRing J 0,TrialSegment.OnDisc l p.phase γ 0 F := by
    rintro _ ⟨D,hD,rfl⟩
    exact hv.slow hy hD.legal (p.large.comp hl)
  refine ⟨⟨fun _ hF => (terminal ht).ring hF,?_,fun _ hF => ⟨0,hs _ hF⟩⟩,hs⟩
  rintro _ ⟨D,hD,rfl⟩
  refine ⟨(hv.derivative (L:=L) (bg:=bg) hy hD.legal).mono fun _ h => h.1,?_⟩
  intro d hd a
  exact Rate.zero (((h d hd).derivative (L:=L) (bg:=bg) hy hD.legal).mono fun _ h => sub_eq_zero.mpr h.2)

end GraphTangent
end Hilbert16.Flags.Layout

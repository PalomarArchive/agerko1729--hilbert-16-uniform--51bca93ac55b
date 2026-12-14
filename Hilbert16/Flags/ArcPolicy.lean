module

public import Hilbert16.Flags.PilotStrip
public import Hilbert16.Flags.MirrorLayer
public import Hilbert16.Flags.EchoDepth
public import Hilbert16.Flags.StageGap

@[expose] public section

/-! Assumptions on a real pivot at one requested
barrier parameter. The jet reserve is finite. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
variable {bg : Fin (n+1) → (ι→ℂ) → ℂ} {w : ι → ℝ} {F : Tree n (ι→ℂ) (n+1)} {d : ℕ} {A M p W : ℝ}

structure ArcPolicy (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y w : ι → ℝ) (F : Tree n (ι→ℂ) (n+1)) (M A : ℝ) : Prop where
  fixed : L.Fixed M
  enough : M ≤ A
  analytic : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y)
  conj_bg : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z)
  pivot : ∃ E : Tree n (ι→ℂ) (n+1),∃ c : ℝ,L.RowPivot y bg w F E c A
  real_in : L.incoming y bg F.root
  freeze : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (F.centerRow i) S
  gap : L.FlankGaps bg (lift y) F A
  reflection : RealLayers F y

structure ArcReserve (p : ℝ) (d : ℕ) : Prop where
  low : 2 ≤ p
  room : p+4 ≤ (d:ℝ)
  jets : ∃ k : ℕ,p ≤ (k:ℝ) ∧ 2+(3+(4*2+1)+1+(k+3)*2) ≤ d+3

theorem arc_reserves (h : 2 ≤ p) : ∀ᶠ d : ℕ in atTop,ArcReserve p d := by
  obtain ⟨k,hk⟩ := exists_nat_gt p
  filter_upwards [eventually_ge_atTop (2+(3+(4*2+1)+1+(k+3)*2))] with d hd
  have h₁ : (k:ℝ)+4 ≤ d := by exact_mod_cast (show k+4 ≤ d by omega)
  exact ⟨h,by linarith,k,hk.le,by omega⟩

lemma ArcReserve.smaller {q : ℝ} (h : ArcReserve p d) (h₂ : 2 ≤ q) (hp : q ≤ p) : ArcReserve q d :=
  ⟨h₂,by linarith [h.room],let ⟨k,hk,hd⟩ := h.jets; ⟨k,hp.trans hk,hd⟩⟩

namespace Pilot
variable [l.NeBot] (P : L.Pilot m B y) (W : ℝ) (H : L.ArcPolicy bg y w F M A) (hr : ArcReserve p d)
local notation "R" => P.sweep W
local notation "v" => (im ∘ (Prod.snd : β × ℂ → ℂ))
local notation "X" => P.original W bg w F d
local notation "Y" => P.stages W bg w F d
local notation "μ" => P.points W
include H hr

lemma sampled : (X).Sampling bg y d := by
  obtain ⟨_,_,hp⟩ := H.pivot
  exact (P.equipped W).1.sampled_seed H.analytic H.conj_bg hp H.real_in (P.equipped W).2 (P.height W) hr.low hr.room

def protectedAt (P : L.Pilot m B y) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (w : ι → ℝ)
    (F : Tree n (ι→ℂ) (n+1)) (d : ℕ) (A p : ℝ) (u : ℕ) (x : β × ℂ) :=
  L.Protected (P.a x.1) (fun j => bg j ∘ P.draft bg w F d x.1) A B p u x.2

lemma sampled_stages : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ (u : ℕ) (s : Filter (β × ℂ)) (hs₀ : Tendsto id s μ),(∀ᶠ x in s,P.protectedAt bg w F d A p u x) →
      ((Y ε u).reindex hs₀).Sampling bg y d ∧ ((X).reindex hs₀).Shift ((Y ε u).reindex hs₀) d := by
  obtain ⟨_,_,hp⟩ := H.pivot
  have ht := (P.equipped W).1.sampled_stages H.analytic H.conj_bg hp H.real_in (P.equipped W).2 (P.height W)
    H.fixed H.enough hr.low hr.room H.freeze
  rw [P.target W] at ht
  exact ht

lemma master_sample : ∀ᶠ ε in 𝓝[>] (0:ℝ),(Y ε 0).Sampling bg y d ∧ (X).Shift (Y ε 0) d := by
  filter_upwards [P.sampled_stages W H hr] with ε ht
  exact ht 0 μ tendsto_id (.of_forall fun _ => Or.inl rfl)

end Pilot
end Hilbert16.Flags.Layout


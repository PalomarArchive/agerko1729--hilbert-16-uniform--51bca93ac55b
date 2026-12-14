module

public import Hilbert16.Flags.Variations.RestoredRows
public import Hilbert16.Flags.Variations.MirrorPilot
public import Hilbert16.Flags.Variations.MirrorProfile

@[expose] public section

/-! The uniqueness radius need only reach the nearest root.
This yields reflection without selecting any global branch. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "b" => background bg D.seed

variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
local notation "Y" => (ι→ℂ)
open Profile Response Metric
local notation "R" => restored P L bg a ha d k φ ψ
local notation "ρ" => fun x => predictFrom k (φ x) (ψ x)
local notation "e" => active (R) bg B i A p δ

variable [l.NeBot] (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hk : d ≤ k)
    (u : Restoring P L bg a ha d k φ ψ B A p y)
    (v : AtTarget P L bg a ha d k φ ψ B A p i δ)
local notation "σ" => raw (R) bg i
local notation "X" => Site L i σ Prod.snd e
local notation "F" => row (R) i ∘ Prod.fst

open scoped ComplexConjugate

def Reached (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (a : β → α) (ha : Tendsto a m l) (d k : ℕ) (φ ψ : β → ℂ → Y) (B A p : ℝ)
    (i : Fin (n+1)) (δ : ℝ) : Prop :=
  ∀ᶠ x in (restored P L bg a ha d k φ ψ).active bg B i A p δ,
    ∃ s,P.Capture L bg (i.val+1) (rayInput L bg i (a x.1) (predictFrom k (φ x.1) (ψ x.1)) x.2) s ∧
      ‖(restored P L bg a ha d k φ ψ).row i x.1 x.2-predictFrom k (φ x.1) (ψ x.1) x.2‖ ≤ s

omit [l.NeBot] in
include hc hk u v in
theorem AtTarget.reflects (hP : P.Reflects y) (hr : Reached P L bg a ha d k φ ψ B A p i δ) :
    ∀ᶠ x in e,(R).row i x.1 (conj x.2) = conj ∘ (R).row i x.1 x.2 := by
  let w := fun x : β × ℂ => rayInput L bg i (a x.1) ((ρ) x.1) x.2
  have he : e ≤ Ω := inf_le_left
  have hs := (u.pilot.seeded u.seam hk).comp (tendsto_id.mono_left he)
  obtain ⟨C,hC⟩ := v.near
  obtain ⟨_,hs'⟩ := hs.recedes
  obtain ⟨_,ht⟩ := (hs.move hC).recedes
  have hu : Tendsto (Prod.snd ∘ w) e (𝓝 (lift y)) := hs'.target_limit
  have hv : Tendsto (P.restore L bg (i.val+1) ∘ w) e (𝓝 (lift y)) := ht.target_limit
  filter_upwards [hP.restore hc.symm hu hv hr,(u.pilot.reflect u.seam k).filter_mono he,
    hu.eventually hc.symm] with x hh hg hs
  have he : rayInput L bg i (a x.1) ((ρ) x.1) (conj x.2) = mirrorSample (w x) := by
    change lowerPoint i (L.jointPoint bg (a x.1) (conj x.2,predictFrom k (φ x.1) (ψ x.1) (conj x.2))) = _
    change _ = conj ∘ predictFrom k (φ x.1) (ψ x.1) x.2 at hg
    change ∀ j,L.dep j → bg j (conj ∘ predictFrom k (φ x.1) (ψ x.1) x.2) = _ at hs
    rw [hg,L.joint_mirror bg _ hs,mirror_lower]
    rfl
  change P.restore L bg (i.val+1) _ = star (P.restore L bg (i.val+1) (w x))
  rw [he,hh]

omit [l.NeBot] in
include hc hk u in
theorem Restoring.reflects (hP : P.Reflects y)
    (hr : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),Reached P L bg a ha d k φ ψ B A p i δ) :
    ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in (R).active bg B i A p δ,
      (R).row i x.1 (conj x.2) = conj ∘ (R).row i x.1 x.2 := by
  intro i
  filter_upwards [u.rows i,hr i] with δ hv hr
  exact hv.reflects hc hk u hP hr

end Hilbert16.Flags.Layout.Deck

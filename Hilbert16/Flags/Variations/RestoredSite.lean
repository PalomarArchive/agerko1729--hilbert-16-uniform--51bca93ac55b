module

public import Hilbert16.Flags.Variations.TraceInput
public import Hilbert16.Flags.Variations.RowSite
public import Hilbert16.Flags.Variations.RayGuard

@[expose] public section

/-! A guarded solution on the original pilot has all the
cutoff estimates on the active part of the interpolated draft. -/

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


omit [l.NeBot] in
include u hk v in
theorem AtTarget.accurate : (R).Accurate bg B A p d i δ := by
  obtain ⟨C,hC⟩ := v.near
  have he : e ≤ Ω := inf_le_left
  exact (((u.pilot.seeded u.seam hk).comp (tendsto_id.mono_left he)).move hC).accurate

omit [l.NeBot] in
include u hc hp hd in
theorem Restoring.draft : (R).Draft bg B y d :=
  u.seam.draft (by exact_mod_cast (show (0:ℝ) < (d:ℝ) by linarith)) hc.analytic rfl

include hc hA hp hd hk u v in
theorem AtTarget.live (hδ : δ ∈ Ioo (0:ℝ) 1) :
    ∃ H : X,Active H bg (lift y) ∧ P.Healthy bg H ∧ H.masks.Live Prod.snd F := by
  have he : e ≤ Ω := inf_le_left
  obtain ⟨r,hr,K,hK⟩ := u.pilot.neighborhood
  obtain ⟨H,h,hg⟩ := (v.accurate hk u).site (u.draft hc hp hd) hc hA hp hd hδ hr (hK.filter_mono he)
  let seed : β × ℂ → ℂ → Y := (ρ) ∘ Prod.fst
  have ht : Tendsto (fun x => seed x x.2) e (𝓝 (lift y)) := by
    obtain ⟨C,hC⟩ := (u.pilot.seeded u.seam hk).recedes
    exact hC.target_limit.mono_left he
  have hs : P.SolvedRay L bg i e (a ∘ Prod.fst) Prod.snd seed (ψ ∘ Prod.fst) σ :=
    ⟨.of_forall fun _ => rfl,v.captured,hg.source h ht
      (((u.pilot.regular u.seam k).filter_mono he).mono fun _ h => h.continuousAt),
      (u.pilot.within u.seam k).filter_mono he⟩
  have hu := v.guarded.healthy h (hs.solves v.guarded)
  exact ⟨H,h,hu,hs.live hu h hg⟩

include hc hA hp hd hk u
theorem Restoring.live (i : Fin (n+1)) : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    ∃ H : Site L i (raw (R) bg i) Prod.snd (active (R) bg B i A p δ),
      Active H bg (lift y) ∧ P.Healthy bg H ∧ H.masks.Live Prod.snd (row (R) i ∘ Prod.fst) := by
  filter_upwards [u.rows i,TestPath.small_parameters (by norm_num : (0:ℝ)<1/2)] with δ hv hδ
  exact hv.live hc hA hp hd hk u ⟨hδ.1,by linarith [hδ.2]⟩

end Hilbert16.Flags.Layout.Deck

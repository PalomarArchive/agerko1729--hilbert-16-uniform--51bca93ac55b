module

public import Hilbert16.Flags.Variations.TraceInput
public import Hilbert16.Flags.Variations.RowSite
public import Hilbert16.Flags.ProfileOrigin

@[expose] public section

/-! Pass from the angular region for a finite draft to the
corrected high-order request at the same anchor and height. -/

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

open Asymptotics
local notation "T" => scene (R) bg B (ρ)

structure SolvedTrace (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (a : β → α) (m : Filter β) (B : ℝ) (y : ι → ℝ) (φ ψ : β → ℂ → Y) : Prop where
  seam : SeamJets m B y φ
  pilot : PilotTrace P m B φ ψ
  trace : ∀ᶠ x in late m B,∀ᶠ t:ℝ in 𝓝 x.2.re,P.solves (n+1) (L.jointPoint bg (a x.1) (t,φ x.1 t))

namespace SolvedTrace
variable (h : SolvedTrace P L bg a m B y φ ψ)
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hk : d ≤ k)
    {q z : ℝ}
include h hc

theorem origin (hk' : 0 < k) : P.Origin bg y (T) (φ ∘ Prod.fst) k := by
  let Q := fun x : β × ℂ => request k (φ x.1) x.2 ((ρ) x.1 x.2)
  refine ⟨ha.comp late.far,h.trace,h.pilot.seeded h.seam le_rfl,hk',
    .of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  have hg := ArcCenters.near_background hc.analytic h.seam.limit
  filter_upwards [h.seam.regular,hg] with x hx hg
  change (T).Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0))
  have h₀ : lift (Q x).center = φ x.1 x.2.re := hx.2.self_of_nhds
  have h₁ : lift ((Q x).jets 0) = deriv (φ x.1) (x.2.re:ℂ) := by
    change lift (retract (iteratedDeriv 1 _ _)) = _
    rw [living_jet hx.1 hx.2,iteratedDeriv_one]
  have he (j) : (fun t:ℝ => (T).background x j t) = (bg j ∘ φ x.1) ∘ ofReal := by
    funext t
    change bg j (predictFrom k (φ x.1) (ψ x.1) t) = bg j (φ x.1 t)
    rw [predictFrom_axis]
  rw [h₀,h₁]
  refine ⟨fun _ _ => rfl,fun j _ => (congrFun (he j) x.2.re).symm,fun j hj => ?_⟩
  rw [he]
  exact ((hg j hj).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hx.1.differentiableAt.hasDerivAt).comp_ofReal

include hk in
theorem shift [l.NeBot] (hd : 0 < d) : ((R).sample bg B).Shift (T) d := by
  have hs := h.seam.draft (D:=R) hd hc.analytic rfl
  obtain ⟨C,hC⟩ := (h.pilot.seeded h.seam hk).accurate
  refine (hs.sampling.retarget (U:=T) hc.analytic rfl rfl (.of_forall fun _ _ _ => rfl)
    (.of_forall fun x j _ => Filter.Eventually.of_forall fun t => ?_) (IsBigO.of_bound C ?_)).2
  · change bg j (predictFrom k (φ x.1) (ψ x.1) t) = bg j (predict d (φ x.1) t)
    rw [predictFrom_axis,predict_axis]
  filter_upwards [hC] with x hx
  change ‖predictFrom k (φ x.1) (ψ x.1) x.2 - predict d (φ x.1) x.2‖ ≤ C*‖|x.2.im|^(d+3)‖
  rwa [Real.norm_of_nonneg (by positivity)]

include hA hp hd hk in
theorem active [l.NeBot] (hq : p < q) (hδ : 0 ≤ δ) (hz : δ < z) : e ≤ (T).part A q i z := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < (d:ℝ) by linarith)
  have H := h.shift (ha:=ha) hc hk hd'
  obtain ⟨S⟩ := (h.seam.draft (D:=R) hd' hc.analytic rfl).sampling.attains hc.analytic hc.symm
  have ht : Tendsto id e Ω := tendsto_id.mono_left inf_le_left
  have hw := (H.reindex ht).active (S.reindex ht) (by linarith [hc.fixed.large] : 0 ≤ A) hp hq hd
    hδ hz (TargetFamily.part_here («P»:=(R).sample bg B) (i:=i))
  exact le_inf inf_le_left (le_principal_iff.mpr hw)

end SolvedTrace
end Hilbert16.Flags.Layout.Deck


module

public import Hilbert16.Flags.SeamArrival
public import Hilbert16.Flags.MirrorLayer

@[expose] public section

/-! The terminal projected parameter stays in a compact subset
of the prescribed ordinary image, and respects conjugation
in both moving and individual tests. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
local notation "ψ" => (fun x => Gaussian.Request.path (Q x) y 1 0)

variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
local notation "𝒟" => restored P L bg a ha r k (state g a φ) φ

local notation "X" => base L bg a φ b
variable {J : Set (ι→ℂ)} (h : Pilot m B y φ) (hb : AnalyticAt ℂ b (lift y))
include h hb

lemma Pilot.end_limit : Tendsto (Prod.snd ∘ X) (late m B) (𝓝 (b (lift y))) :=
  hb.continuousAt.tendsto.comp h.limit

lemma Pilot.end_returns : ∀ᶠ x in m,Tendsto (fun z => (X (x,z)).2) onward (𝓝 (b (lift y))) :=
  h.returns.mono fun _ ht => hb.continuousAt.tendsto.comp ht

lemma Pilot.compact (hj : b ⁻¹' J ∈ 𝓝 (lift y)) :
    ∃ K ⊆ J,IsCompact K ∧ (∀ᶠ x in late m B,(X x).2∈K) ∧ (∀ᶠ x in m,∀ᶠ z in onward,(X (x,z)).2∈K) := by
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hj hb.eventually_analyticAt)
  have hv : ∀ᶠ x in late m B,(X x).2∈b '' closedBall (lift y) r := by
    filter_upwards [h.limit.eventually (closedBall_mem_nhds (lift y) hr)] with x hx
    exact ⟨_,hx,rfl⟩
  exact ⟨_,image_subset_iff.mpr fun _ hx => (hu hx).1,
    (isCompact_closedBall _ _).image_of_continuousOn (fun _ hx => (hu hx).2.continuousAt.continuousWithinAt),hv,individual hv⟩

lemma Pilot.endpoints [l.NeBot] (ht : (𝒟).At bg ε T) (hR : R₀ ≤ B)
    (hj : b ⁻¹' J ∈ 𝓝 (lift y)) : ∃ K ⊆ J,T.Endpoints (route 𝒟 bg ε X) K := by
  obtain ⟨K,hK,hc,hx,_⟩ := h.compact (L:=L) (bg:=bg) (a:=a) hb hj
  exact ⟨K,hK,hc,hx.filter_mono (ht.late hR)⟩

variable (hr : ∀ᶠ z in 𝓝 (lift y),b (star z)=star (b z))
    (hs : ∀ᶠ z in 𝓝 (b (lift y)),∀ j,L.dep j → bg j (star z)=star (bg j z))
include hr hs

lemma Pilot.end_mirror : ∀ᶠ x in late m B,X (x.1,conj x.2)=star (X x) := by
  filter_upwards [h.mirror,h.limit.eventually hr,(h.end_limit (L:=L) (a:=a) (bg:=bg) hb).eventually hs] with x hm hr hs
  change b (star (φ x.1 x.2))=star (b (φ x.1 x.2)) at hr
  unfold base
  rw [hm,hr]
  exact L.joint_mirror bg (a x.1) hs

lemma Pilot.end_reflect : ∀ᶠ x in m,∀ᶠ z in onward,X (x,conj z)=star (X (x,z)) :=
  individual (h.end_mirror hb hr hs)

end Hilbert16.Flags.RealProfile



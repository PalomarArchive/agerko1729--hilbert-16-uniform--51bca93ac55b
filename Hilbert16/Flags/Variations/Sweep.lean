module

public import Hilbert16.Flags.Variations.SweepEdge
public import Hilbert16.Flags.ProfileTipLink

@[expose] public section

/-! Moving both ends of a junction in the same ordinary
direction gives the transitions needed for differentiation. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
attribute [local irreducible] sampleBorder

namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {F : (ι→ℂ) →L[ℂ] ℂ} {j k : Junction n (ι→ℂ)}
  {D : Tree n (ι→ℂ) (n+1)} {R : L.Register bg y} {J : Set (ι→ℂ)}
  {e : Filter (j.ι × ℂ)}
local notation "Δ" => (fun x => stride F (j.before x) (j.after x))
local notation "Γ" => (fun x => P.swing L bg i v (j.after x))
local notation "𝒢" => (fun x => P.arc L bg i v (j.before x))

local notation "γ" => (fun x => P.arc L bg (prev i) v (j.after x))
local notation "V" => (re ∘ j.phase ∘ Prod.fst)
local notation "T" => (P.motion L bg v)

structure Sweep (P : Profile n ι) (R : L.Register bg y) (i : Fin (n+1)) (v : Y) (j : Junction n Y)
    (e : Filter (j.ι × ℂ)) : Prop where
  bound : P.SweepBound L bg i v j e
  edge : P.sweepEdge L bg i v j e bound ∈ R.restrictions.edge i.val
  reaches : Reaches j e
  starts : (fun x => P.arc L bg i v (j.before x) 0) =ᶠ[j.l] j.before
  starts' : (fun x => P.swing L bg i v (j.after x) 0) =ᶠ[j.l] j.after
  upper : P.Captured L bg i v j.before e
  lower : i ≠ 0 → P.Captured L bg (prev i) v j.after e
  terminal : i = 0 → Tendsto (fun x : j.ι × ℂ => (j.after x.1).2+x.2 • v) e (𝓝 (lift y))

variable [l.NeBot] (hc : L.FreezeContext M y bg) (hl : R.Linked) (ho : R.Watches hc)
  (hp : P.valid L bg R J) (hs : P.Safety R)
include hc hl ho hp hs

theorem Sweep.actions (h : P.Sweep R i v j e) :
    DiscActions e j.phase 𝒢 ((T).sense L bg (i.val+1)) (R.panel.fields (i.val+1)) := by
  have hv : Tendsto V e atTop := j.large.comp h.bound.1
  have hw : R.Views i i (uncurry 𝒢) e := Register.restricted_upper hc hl ho h.edge le_rfl
  obtain ⟨H,hH,hu,h₁,_⟩ := hw.costs_of_close hc hv h.bound.2
  have hg := hw.guarded P hs
  have hT : (T).OnDisc R j H :=
    ⟨fun d _ => h.upper.follows (h.upper.healthy hH hg) hH hg hv hu h₁ d,hw.formulas⟩
  exact hT.actions (hp.2 v)

theorem Sweep.trial (h : P.Sweep R i v j e) (ht : P.OrdinaryReady (lift y)) (hy : lift y ∈ J) :
    R.panel.DiscTrial J i.val ((T).sense L bg) j e Γ := by
  by_cases hi : i = 0
  · subst i
    simp only [swing,Fin.val_zero,↓reduceIte]
    exact ht.tip_trial (h.terminal rfl) hp hy h.bound.1
  have hb : (prev i).val+1=i.val := by
    have hv : i.val≠0 := fun h => hi (Fin.ext h)
    simp only [prev];omega
  have hv : Tendsto V e atTop := j.large.comp h.bound.1
  have hw : R.Views i (prev i) (uncurry Γ) e := Register.restricted_lower hc hl ho h.edge hb le_rfl
  have hh := h.bound.restricted hl hi h.edge
  simp only [swing,ite_eq_right hi] at hw hh ⊢
  obtain ⟨H,hH,hu,h₁,h₂⟩ := hw.costs_of_close hc hv hh
  have hg := hw.guarded P hs
  have ha := h.lower hi
  have hT : (T).OnDisc R j H :=
    ⟨fun d _ => ha.follows (ha.healthy hH hg) hH hg hv hu h₁ d,hw.formulas⟩
  have hh := hT.trial (hp.2 v) (h₂ (by omega))
  rwa [hb] at hh

end Profile
end Hilbert16.Flags.Layout

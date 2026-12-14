module

public import Hilbert16.Flags.LinkRelay
public import Hilbert16.Flags.ProfilePinRoots

@[expose] public section

/-! Both equations of the pivot hold on the new comparison data. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Deck TargetFamily
variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
local notation "𝒞" => (fun x => request d (φ x) (T.place x) (T.ord x))

variable {r s : ℕ} {e : Filter β}
local notation "𝒂" => proposed bg T
local notation "𝒃" => P.regained bg T i
local notation "𝓕" => Tree.root (D.centralBranch (i.val+1))
local notation "R" => T.heightPow
local notation "Γ" => (uncurry (fun x => P.arc L bg i v (𝒂 x)))

variable {F : (ι→ℂ) →L[ℂ] ℂ}
local notation "θ" => (chosen (P.step v D) bg T F)
local notation "𝒩" => (regained (P.step v D) bg T)
local notation "Λ" => (discs e (R s))
local notation "𝒰" => (fun i x => P.arc L bg i v (𝒂 x))
local notation "𝒟" => (fun (i : Fin (n+1)) => Tree.root (D.centralBranch (i.val+1)))
open TrialSegment
variable {a b : β → Point n (ι→ℂ)} {W : Set α} {C : L.Register bg y}
local notation "Q" => (P.step v D)
local notation "Z" => (T.sweep bg v (R s))
local notation "𝒲" => TrialSegment.zone e
local notation "ℋ" => (height i ∘ a)
local notation "Δ" => (fun x => stride F (a x) (b x))
local notation "τ" => (fun x : β × ℝ => θ (prev i) (Prod.fst x) + Complex.ofReal (Prod.snd x)*Δ (Prod.fst x))
local notation "𝓑" => lift y
variable {tag : β → α × ℂ}
local notation "𝒑" => (fun x : β × ℝ => P.upperAlong L bg i v F (a (Prod.fst x)) (b (Prod.fst x)) (Prod.snd x))
local notation "𝒒" => (fun x : β × ℝ => P.lowerAlong L bg i v F (a (Prod.fst x)) (b (Prod.fst x)) (Prod.snd x))
local notation "ℰ" => (fun x => P.swing L bg i v (b x) (Δ x))
local notation "𝓕₀" => (fun x => (x,θ i x))
local notation "𝓕₁" => (fun x : β × ℝ => (Prod.fst x,τ x))
local notation "ℓ" => (P.lowerAt bg Z i)
local notation "𝓤" => (P.regained bg Z i)
local notation "𝓢" => (Sourced Q bg y A p k W i a b tag e T φ)
variable [l.NeBot] {Z' : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
    {G : Set (L.RaySet bg y)}
local notation "𝓡" => (Outward.triple Z' E' G)
local notation "𝓣" => (Outward.together Z' E' G)
local notation "𝓜" => (TracePoint n Y (α × ℂ))
attribute [local irreducible] sampleBorder

theorem Sourced.zeros (H : 𝓢) (hq : (Q).OrdinaryReady 𝓑)
    (hroot : (Q).PinRoot L bg y B A (p+1) d W) (hd : 0<d) (hk : d≤k) :
    (∀ᶠ x in e,(D.centralBranch (i.val+1)).root (a x)=0 ∧ (D.centralBranch i.val).root (b x)=0) ∧
    (i=0 → ∀ᶠ x in e,L.Balanced bg (b x) ∧ P.solves 0 (b x)) := by
  have hz := hroot.test (H.landing.lower hd hk) H.anchors
  have ha : ∀ᶠ x in e,(D.centralBranch (i.val+1)).root (a x)=0 := by
    filter_upwards [H.upper.apply (hz i),H.before] with x hz he
    rw [he];exact hz.2
  by_cases hi : i=0
  · subst i
    have hb := H.landing.tip_solves hq H.lower.base H.after
    exact ⟨ha.and (hb.mono fun _ h => h.2.2),fun _ => hb.mono fun _ h => ⟨h.1,h.2.1⟩⟩
  have hj : (prev i).val+1=i.val := by
    have hi' : i.val ≠ 0 := fun he => hi (Fin.ext he)
    change i.val-1+1=i.val;omega
  have hb := H.after
  rw [lowerAt,ite_eq_right hi] at hb
  refine ⟨ha.and ?_,fun hi' => (hi hi').elim⟩
  filter_upwards [H.lower.apply (hz (prev i)),hb] with x hz he
  rw [he,←hj];exact hz.2

theorem Sourced.centered (H : 𝓢) (hi : ∀ᶠ x in e,P.Pulse bg T v D F i s x)
    (hq : (Q).OrdinaryReady 𝓑) (hs : P.Safety C) (hv : P.Limited C v) (hz : Seen C i 𝓤 (Z).place Λ) :
    Tendsto (Prod.snd ∘ a) e (𝓝 𝓑) ∧ Tendsto (Prod.snd ∘ b) e (𝓝 𝓑) := by
  have ht : Tendsto 𝓕₀ e Λ := discs.select (hi.mono fun _ h => h.1.1)
  obtain ⟨⟨_,hg⟩,_⟩ := hz.inspect hs hv
  have ha : Tendsto (Prod.snd ∘ a) e (𝓝 𝓑) := by
    refine (hg.base.comp ht).congr' ?_
    filter_upwards [H.before,hi] with x ha hi
    exact congrArg Prod.snd (ha.trans (hi.endpoint hi).1).symm
  refine ⟨ha,?_⟩
  by_cases h₀ : i=0
  · subst i
    exact (H.landing.tip_move (v:=v) hq H.upper.base H.after).2.2
  obtain ⟨_,c,hc,h⟩ := (H.gap h₀).rate H.large
  have hh := (h.vanishesAt H.large hc).add ha
  simpa only [comp_def,sub_add_cancel,zero_add] using hh

end Profile
end Hilbert16.Flags.Layout

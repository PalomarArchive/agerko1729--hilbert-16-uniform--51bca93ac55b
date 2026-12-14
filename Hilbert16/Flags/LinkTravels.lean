module

public import Hilbert16.Flags.LinkMotion
public import Hilbert16.Flags.LinkTerminal
public import Hilbert16.Flags.Variations.Source

@[expose] public section

/-! The shifts at two neighbouring levels define a common path of independent inputs. -/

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


theorem Sourced.endpoint (H : 𝓢) (hi : ∀ᶠ x in e,P.Pulse bg T v D F i s x)
    (hj : ∀ᶠ x in e,P.Pulse bg T v D F (prev i) s x)
    (hp : P.OrdinaryReady 𝓑) (hq : (Q).OrdinaryReady 𝓑)
    (hf : ∀ w ∈ (Q).offsets,w-F w • v ∈ P.offsets) (hu : Tendsto (Prod.snd ∘ a) e (𝓝 𝓑)) :
    Tendsto 𝓕₀ e Λ ∧ a =ᶠ[e] 𝓤 ∘ 𝓕₀ ∧ ℰ =ᶠ[e] ℓ ∘ 𝓕₀ := by
  refine ⟨?_,?_,?_⟩
  · intro S hS
    exact ((discs.every.mp hS).and hi).mono fun x hx => hx.1 _ hx.2.1.1
  · filter_upwards [H.before,hi] with x ha hi
    exact ha.trans (hi.endpoint hi).1
  by_cases h₀ : i=0
  · subst i
    exact H.landing.tip_transfer hp hq hf H.upper.base H.before H.after hu
  have hd : b =ᶠ[e] lowerAt Q bg T i := H.after
  rw [lowerAt,ite_eq_right h₀] at hd
  simp only [lowerAt,swing,ite_eq_right h₀]
  filter_upwards [H.before,hd,hi,hj] with x ha hb hi hj
  rw [ha,hb]
  exact (hi.endpoint hj).2

theorem Sourced.segment (H : 𝓢) (hi : ∀ᶠ x in e,P.Pulse bg T v D F i s x)
    (hj : ∀ᶠ x in e,P.Pulse bg T v D F (prev i) s x)
    (h₀ : i≠0) :
    Tendsto 𝓕₁ 𝒲 Λ ∧ 𝒑 =ᶠ[𝒲] 𝓤 ∘ 𝓕₁ ∧ 𝒒 =ᶠ[𝒲] ℓ ∘ 𝓕₁ ∧
    (fun x => P.arc L bg (prev i) v (b x) 0) =ᶠ[e] b ∧
      ∀ᶠ x in 𝒲,∃ r,P.Capture L bg ((prev i).val+1)
        (shift v (lowerPoint (prev i) (b x.1)) ((↑(x.2:ℝ):ℂ)*Δ x.1)) r := by
  have hf : Tendsto Prod.fst 𝒲 e := tendsto_fst
  have ht : ∀ᶠ x in 𝒲,x.2 ∈ Icc (0:ℝ) 1 := tendsto_snd.eventually (eventually_mem_principal _)
  have hb := H.after
  rw [lowerAt,ite_eq_right h₀] at hb
  have hh : ∀ᶠ x in 𝒲,‖τ x‖ ≤ R s x.1 ∧ 𝒑 x = 𝓤 (x.1,τ x) ∧
      𝒒 x = ℓ (x.1,τ x) ∧ ∃ r,P.Capture L bg ((prev i).val+1)
        (shift v (lowerPoint (prev i) (b x.1)) ((↑(x.2:ℝ):ℂ)*Δ x.1)) r := by
    filter_upwards [ht,hf.eventually H.before,hf.eventually hb,hf.eventually hi,hf.eventually hj]
      with x ht ha hb hi hj
    simp only [ha,hb,upperAlong,lowerAlong,swing,lowerAt,ite_eq_right h₀]
    exact ⟨hi.blend hj ht,(hi.chord hj ht).1.1,(hi.chord hj ht).2⟩
  refine ⟨?_,hh.mono (fun _ h => h.2.1),hh.mono (fun _ h => h.2.2.1),?_,hh.mono (fun _ h => h.2.2.2)⟩
  · intro S hS
    exact ((hf.eventually (discs.every.mp hS)).and hh).mono fun x hx => hx.1 _ hx.2.1
  filter_upwards [hb,hj] with x hb hj
  rw [hb];exact hj.initial

end Profile
end Hilbert16.Flags.Layout

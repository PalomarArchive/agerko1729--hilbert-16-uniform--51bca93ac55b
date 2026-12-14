module

public import Hilbert16.Flags.LinkMotion
public import Hilbert16.Flags.Variations.Source

@[expose] public section

/-! The exponential separation between levels controls the complete comparison path. -/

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
local notation "τ" => (fun x : β × ℝ => θ (prev i) (Prod.fst x) + (Prod.snd x:ℂ)*Δ (Prod.fst x))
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

theorem Sourced.gapAlong (H : 𝓢) (h₀ : i≠0)
    (hi : ∀ᶠ x in e,P.Pulse bg T v D F i s x)
    (hj : ∀ᶠ x in e,P.Pulse bg T v D F (prev i) s x)
    (hs : P.Safety C) (hv : P.Limited C v) (hz : Seen C i 𝓤 (Z).place Λ) :
    L.ExponentialGap bg i (a ∘ Prod.fst) 𝒑 𝒲 := by
  have hf : Tendsto Prod.fst 𝒲 e := tendsto_fst
  have ht : ∀ᶠ x in 𝒲,x.2 ∈ Icc (0:ℝ) 1 := tendsto_snd.eventually (eventually_mem_principal _)
  have hb := H.after
  rw [lowerAt,ite_eq_right h₀] at hb
  obtain ⟨m,hm,hbound⟩ := Grid.lipschitz (hi.mono fun _ h => h.2) hs hv hz
  obtain ⟨c,hc',d,hd⟩ := H.gap h₀
  let K := m*‖F‖
  have hK : 0 ≤ K := mul_nonneg hm (norm_nonneg _)
  have hgap : L.ExponentialGap bg i (a ∘ Prod.fst) 𝒑 𝒲 := by
    refine ⟨c,hc',K+d,?_⟩
    filter_upwards [ht,hf.eventually H.before,hf.eventually hb,hf.eventually hi,hf.eventually hj,
      hf.eventually hbound,hf.eventually hd] with x ht ha hb hi hj hu hd
    refine ⟨L.rebuild_balanced bg _,?_,?_⟩
    · intro j hj; symm; exact L.regenerated_free bg hj _
    have hu := hi.distance hj hm hu ht
    rw [← ha,← hb] at hu
    have hk : K ≤ Real.exp K := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp K)
    rw [add_sub_assoc,Real.exp_add]
    exact hu.trans (mul_le_mul hk hd.2.2 (norm_nonneg _) (Real.exp_pos _).le)
  exact hgap

theorem Sourced.growthAlong (H : 𝓢) (h₀ : i≠0) : SideGrowth y i (a ∘ Prod.fst) 𝒲 := by
  have hf : Tendsto Prod.fst 𝒲 e := tendsto_fst
  have hg := H.growth h₀
  exact ⟨hg.large.comp hf,hg.center.comp hf,fun j hj _ ho => hf.eventually (hg.scales j hj _ ho),
    fun _ ho => hf.eventually (hg.cost _ ho),hf.eventually hg.off⟩

theorem Sourced.pairedAlong [l.NeBot] (H : 𝓢) (h₀ : i≠0)
    (hi : ∀ᶠ x in e,P.Pulse bg T v D F i s x)
    (hj : ∀ᶠ x in e,P.Pulse bg T v D F (prev i) s x)
    (hs : P.Safety C) (hv : P.Limited C v) (hz : Seen C i 𝓤 (Z).place Λ)
    (hc : L.FreezeContext M y bg) :
    L.Paired bg i (a ∘ Prod.fst) 𝒑 𝒲 := by
  have hf : Tendsto Prod.fst 𝒲 e := tendsto_fst
  refine ExponentialGap.paired hc (H.gapAlong h₀ hi hj hs hv hz) (H.growthAlong h₀) ?_
  filter_upwards [hf.eventually H.before] with x hx
  change L.Balanced bg (a x.1)
  rw [hx]
  exact L.joint_balanced bg _ _

end Profile
end Hilbert16.Flags.Layout

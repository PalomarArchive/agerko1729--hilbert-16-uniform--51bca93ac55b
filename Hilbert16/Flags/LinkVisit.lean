module

public import Hilbert16.Flags.LinkOrder
public import Hilbert16.Flags.LinkRoot

@[expose] public section

/-! Registration of both the restored endpoint and the segment joining consecutive inputs. -/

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
theorem LinkOrder.visit (hh : P.LinkOrder v D F Z' E' G A B p k W)
    (H : 𝓢) (hp : P.OrdinaryReady 𝓑) (hq : (Q).OrdinaryReady 𝓑)
    (hf : ∀ w ∈ (Q).offsets,w-F w • v ∈ P.offsets)
    (hs : P.Safety C) (hv : P.Limited C v) (hsub : (𝓡).Fewer C)
    (hc : L.FreezeContext M y bg) (hA : M≤A) (hP : 2≤p) :
    P.PassageLink Z' E' G i v D F a b tag e := by
  rcases m.eq_or_neBot with hm|hm
  · exact PassageLink.empty (bot_unique (H.upper.base.trans_eq hm))
  obtain ⟨s,d,r,c,hs',hps,hsd,hdk,hr,hrk,hc',hcs,hpin,hroot,hret⟩ := hh
  have hD : (discs m (R s)).NeBot :=
    (discs.select (s:=0) (.of_forall fun _ => by simp [heightPow])).neBot
  have ht := H.landing.previous.lower hs' (hsd.trans hdk)
  have h₁ := ht.carries (v:=v) hc (hc.fixed.pos.le.trans hA) (hP.trans (lt_add_one p).le) hps H.upper
  have h₂ := ht.carries (v:=v) hc (hc.fixed.pos.le.trans hA) (hP.trans (lt_add_one p).le) hps H.lower
  have hret := hret ((ht.sweep v).lower hc' hcs) (discs.base.eventually H.anchors)
  obtain ⟨ξ,hξ,hξ'⟩ := hret.sight h₁
  have hz : Seen C i (P.regained bg (T.sweep bg v (R s)) i) (T.sweep bg v (R s)).place (discs e (R s)) :=
    ⟨ξ,hsub.1 _ hξ,hξ'⟩
  have ht := hpin.test (H.landing.lower (hs'.trans_le hsd) hdk) H.anchors
  have hi := H.upper.apply (ht i)
  have hj := H.lower.apply (ht (prev i))
  obtain ⟨hu,hw⟩ := H.centered hi hq hs hv hz
  obtain ⟨h₀,hb⟩ := H.zeros hq hroot hr hrk
  obtain ⟨ht,ha,hb'⟩ := H.endpoint hi hj hp hq hf hu
  refine ⟨hu,hw,h₀,hb,H.relay hret h₁ h₂ ht ha hb',fun hn => ?_⟩
  obtain ⟨ht,ha,hb,hr,hc'⟩ := H.segment hi hj hn
  refine ⟨H.relay hret h₁ h₂ ht ha hb,H.pairedAlong hn hi hj hs hv hz hc,?_,hr,hc'⟩
  exact fun _ h => h (H.gapAlong hn hi hj hs hv hz) (H.growthAlong hn)

end Profile
end Hilbert16.Flags.Layout

module

public import Hilbert16.Flags.LinkRelay
public import Hilbert16.Flags.ProfilePinRoots

@[expose] public section

/-! Finite choices of jet order and anchor set for a single implicit transition. -/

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

def LinkOrder (P : Profile n ι) (v : Y) (D : Tree n Y (n+1)) (F : Y →L[ℂ] ℂ)
    (Z' : Set (Deck.SampleSet L bg y)) (E' : Set (TestPath.FixedSet L bg y)) (G : Set (L.RaySet bg y))
    (A B p : ℝ) (k : ℕ) (W : Set α) : Prop :=
  ∃ s d r b : ℕ,0<s ∧ p+1≤(s:ℝ) ∧ s≤d ∧ d≤k ∧ 0<r ∧ r≤k ∧ 0<b ∧ b≤ s ∧
    P.PinPulse L bg y B A (p+1) d W v D F s ∧
    (P.step v D).PinRoot L bg y B A (p+1) r W ∧ P.Returns L bg y B A (p+1+1) b W Z' E' G

omit [l.NeBot] in
lemma Pinned.mono {Z₀ : Fin (n+1) → Snapshot α n ι → Prop}
    (h : P.Pinned L bg y B A p d W Z₀) {W' : Set α} (hw : W'⊆W) : P.Pinned L bg y B A p d W' Z₀ := by
  intro i
  obtain ⟨δ,hd,h⟩ := h i
  exact ⟨δ,hd,fun ht ha => h ht (ha.mono fun _ h => hw h)⟩

theorem LinkOrder.mono (h : P.LinkOrder v D F Z' E' G A B p k W) {W' : Set α} (hw : W'⊆W)
    {k' : ℕ} (hk : k≤k') : P.LinkOrder v D F Z' E' G A B p k' W' := by
  obtain ⟨s,d,r,b,hs,hs',hd,hdk,hr,hrk,hb,hbs,hP,hQ,hR⟩ := h
  exact ⟨s,d,r,b,hs,hs',hd,hdk.trans hk,hr,hrk.trans hk,hb,hbs,
    Pinned.mono hP hw,Pinned.mono hQ hw,fun ht ha => hR ht (ha.mono fun _ h => hw h)⟩

theorem link_order (h : P.Pulses L bg y B A (p+1) v D F) (hr : PreparedAt Q L bg y B A (p+1))
    (hret : ∃ b>0,∃ W ∈ l,P.Returns L bg y B A (p+1+1) b W Z' E' G) :
    ∃ k,∃ W ∈ l,P.LinkOrder v D F Z' E' G A B p k W := by
  obtain ⟨b,hb,W,hW,hret⟩ := hret
  obtain ⟨a,ha⟩ := exists_nat_gt (p+1)
  obtain ⟨s,hs,d,hd,hs',U,hU,hp⟩ := ((eventually_ge_atTop (a+b)).and h.pins).exists
  obtain ⟨r,hr,V,hV,hq⟩ := pin_root hr
  exact ⟨d+r,W∩U∩V,inter_mem (inter_mem hW hU) hV,s,d,r,b,hs',
    ha.le.trans (by exact_mod_cast (show a≤ s by omega)),hd,by omega,hr,by omega,hb,by omega,
    Pinned.mono hp (fun _ h => h.1.2),Pinned.mono hq (fun _ h => h.2),fun ht ha => hret ht (ha.mono fun _ h => h.1.1)⟩

theorem Relay.empty (he : e=⊥) : Relay Z' E' G i a b tag e := by
  subst e
  refine ⟨tendsto_bot,fun _ _ => ?_⟩
  exact pool_pairs (tag:=tag) tendsto_bot ((L.commonRim_single y bg 0 i 2 le_rfl).mono (by simp))

theorem PassageLink.empty (he : e=⊥) : P.PassageLink Z' E' G i v D F a b tag e := by
  have hu : 𝒲=⊥ := by simp [TrialSegment.zone,he]
  refine ⟨by rw [he];exact tendsto_bot,by rw [he];exact tendsto_bot,by simp [he],by simp [he],
    Relay.empty he,fun _ => Relay.empty hu |> fun hz => ⟨hz,?_,?_,?_,?_⟩⟩
  · exact ⟨by simp [hu],by simp [hu],fun _ _ => by rw [hu];exact tendsto_bot⟩
  · simp [hu]
  · simp [he,EventuallyEq]
  · simp [hu]

end Profile
end Hilbert16.Flags.Layout

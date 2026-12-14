module

public import Hilbert16.Flags.LinkRelay
public import Hilbert16.Flags.Variations.ChordRegistered
public import Hilbert16.Flags.ProfileCarry
public import Hilbert16.Flags.ProfileTipLink

@[expose] public section

/-! Previous observations certify the entire Taylor comparison for a solved coordinate. -/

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

variable {j : Junction n (ι→ℂ)} {tr : j.ι → α × ℂ} {side : Bool} {J : Set (ι→ℂ)}
local notation "𝓛" => (P.PassageLink Z' E' G i v D F j.before j.after tr j.l)
local notation "𝒯" => (P.motion L bg v)

theorem PassageLink.retie (h : 𝓛) (ho : L.SingleBorder y bg i side (map j.before j.l))
    (hφ : j.phase =ᶠ[j.l] coord i ∘ j.before) (hf : (𝓡).Fewer C) :
    P.retie L bg i v F j ∈ C.restrictions.edge i.val :=
  PairsAt.edge (j:=P.retie L bg i v F j) ((h.endpoint.pairs side ho).fewer hf) hφ

theorem PassageLink.crossed (h : 𝓛) (ho : L.SingleBorder y bg i side (map j.before j.l))
    (hφ : j.phase =ᶠ[j.l] coord i ∘ j.before) (hf : (𝓡).Fewer C)
    (hc : L.FreezeContext M y bg) (hl : C.Linked) (hw : C.Watches hc)
    (hr : (𝒯).Regular L bg C J) (hs : P.Safety C)
    (hp : P.OrdinaryReady 𝓑) (hx : P.valid L bg C J) (hy : 𝓑∈J)
    (hd : D.Clean) (ha : AnalyticAt ℂ D.centerValue 𝓑)
    (E : (𝒯).Derivative L bg D C J) (ht : C.Limits E.tree (E.tree.centerValue 𝓑)) :
    P.Crossed C J v D F i j := by
  obtain ⟨k,hk,hk'⟩ := h.retie ho hφ hf
  refine ⟨Panels.closure_refines hk hk',?_,h.upper,h.lower,h.roots⟩
  by_cases hi : i=0
  · subst i
    exact ChordTest.terminal hp hx hy hd ha h.upper h.lower (h.tip rfl)
  obtain ⟨hu,hh,_,h₀,he⟩ := h.segment hi
  have hb : P.ChordBound L bg i v F j := by
    refine ⟨1,?_⟩
    have hh := (hh.close i le_rfl).norm.eventually_le_const (by simp : ‖(0:ℂ)‖<1)
    have hq : Tendsto Prod.fst (TrialSegment.zone j.l) j.l := tendsto_fst
    filter_upwards [hh,hq.eventually hφ] with x hh hφ
    rw [hφ]
    exact (Complex.abs_re_le_norm _).trans hh
  have hq : Tendsto Prod.fst (TrialSegment.zone j.l) j.l := tendsto_fst
  have ho' := hh.single hc (ho.mono (show map (j.before ∘ Prod.fst) (TrialSegment.zone j.l) ≤
    map j.before j.l from tendsto_map.comp hq))
  have he' : P.chordEdge L bg i v F j hb ∈ C.restrictions.edge i.val :=
    PairsAt.edge (j:=P.chordEdge L bg i v F j hb) ((hu.pairs side ho').fewer hf) .rfl
  refine ChordTest.registered hc hl hw hi hr hs h₀ ?_ hb he' E ht
  apply eventually_map.mpr
  filter_upwards [he] with x hx
  change ∃ r,P.Capture L bg ((prev i).val+1) (shift v (lowerPoint (prev i) (j.after x.1))
    (0+Complex.ofReal x.2*stride F (j.before x.1) (j.after x.1))) r
  rwa [zero_add]

end Profile
end Hilbert16.Flags.Layout

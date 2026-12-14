module

public import Hilbert16.Flags.Variations.TipTrial
public import Hilbert16.Flags.JointDistance
public import Hilbert16.Flags.PanelCompletion

@[expose] public section

/-! A scalar trial between two regions of a solved profile.
Its endpoint is the input for the transition on the earlier graph. -/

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

open TrialSegment Implicit
variable {F : (ι→ℂ) →L[ℂ] ℂ} {C : L.Register bg y} {J : Set (ι→ℂ)}
    {j : Junction n (ι→ℂ)} {e : Filter (j.ι × ℂ)}
local notation "T" => (P.motion L bg v)
local notation "𝒟" => (fun q => Tree.root (D.centralBranch q))
local notation "U" => (Complex.re ∘ j.phase)

def stride (F : Y →L[ℂ] ℂ) (a b : X) := F (a.2-b.2)

def swing (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (i : Fin (n+1)) (v : Y) (a : X) : ℂ → X :=
  if i=0 then P.tipArc L bg v a else P.arc L bg (prev i) v a

def retie (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (i : Fin (n+1)) (v : Y) (F : Y →L[ℂ] ℂ) (j : Junction n Y) : Junction n Y :=
  { j with after := fun x => P.swing L bg i v (j.after x) (stride F (j.before x) (j.after x)) }

local notation "Γ" => (fun x => P.swing L bg i v (j.after x))
local notation "Δ" => (fun x => stride F (j.before x) (j.after x))

def ChordTest (P : Profile n ι) (C : L.Register bg y) (J : Set Y)
    (v : Y) (D : Tree n Y (n+1)) (F : Y →L[ℂ] ℂ) (i : Fin (n+1)) (j : Junction n Y) :=
  let γ := fun x => P.swing L bg i v (j.after x)
  let d := fun x => stride F (j.before x) (j.after x)
  let T' := P.motion L bg v
  (fun x => γ x 0) =ᶠ[j.l] j.after ∧ ∃ m : Filter (j.ι × ℂ),Tendsto (insertChord 0 d) (zone j.l) m ∧
    C.panel.DiscTrial J i.val (T'.sense L bg) j m γ ∧
      Tendsto (T'.partialRow L bg D i.val ∘ uncurry γ) m (𝓝 (T'.partialTip D (lift y)))

theorem ChordTest.trial (ht : P.ChordTest C J v D F i j)
    (ha : P.retie L bg i v F j ∈ (C.panel.closure J).casesAt i.val)
    (hs : Rate j.l U 0 Δ) (hc : (T).partialTip D (lift y) ≠ 0)
    (hb : ∀ᶠ x in j.l,𝒟 (i.val+1) (j.before x) = 0 ∧ 𝒟 i.val (j.after x) = 0) :
    ∃ a : (C.panel.closure J).Trial J i.val ((T).sense L bg) j,a.simple (D.centralBranch (i.val+1)) := by
  obtain ⟨hx,m,hj,hγ,hv⟩ := ht
  have he : {j with after := fun x => Γ x ((0:j.ι → ℂ) x+Δ x)} ∈ (C.panel.closure J).casesAt i.val := by
    simp only [Pi.zero_apply,zero_add];exact ha
  refine ⟨hγ.closure.segment hj hs hx he,?_⟩
  unfold Panels.Trial.simple
  rw [D.centralBranch_next i.isLt]
  exact ⟨fun _ => Rate.zero (hb.mono fun _ h => h.1),fun _ => Rate.zero (hb.mono fun _ h => h.2),
    _,hc,hv.comp hj⟩

end Profile
end Hilbert16.Flags.Layout

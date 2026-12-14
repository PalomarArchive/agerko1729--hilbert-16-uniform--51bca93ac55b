module

public import Hilbert16.Flags.ProfileControl
public import Hilbert16.Flags.Intrinsic.PacketGuards
public import Hilbert16.Flags.DeckSight

@[expose] public section

/-! Transmission of finite derivative certificates to the
trials used for the next scalar equation. -/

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

open DiscEstimate
variable {J K : Set (ι→ℂ)} {C H : L.Register bg y} {j : ι} {E : Tree n (ι→ℂ) (n+1)}
    {a : ℂ} {W : Window a} {S : Set ℂ} {ξ : Sight L bg y i}
local notation "𝒟" => Tree.root (D.centralBranch (i.val+1))
local notation "δs" => (𝓝[>] (0:ℝ))
local notation "𝒥" => Tree.branch_fits

theorem Safety.checked [l.NeBot] {Z : L.Deck m ι} {d k : ℕ}
    (h : (P.step v D).Safety C) (hv : P.Limited C v)
    (hd : Z.Data bg y M A B p d k) (ht : ∀ i,hd.sight i ∈ C.active i) :
    P.Checked Z bg y B A p v D := by
  obtain ⟨b,hb,hv⟩ := hv
  refine .of_deck hd fun i => ?_
  filter_upwards [h.guarded (ht i),hv i _ (ht i)] with δ hg hv
  exact ⟨hg,b,hb,hv⟩

def Checks (P : Profile n ι) (C : L.Register bg y) (v : Y) (D : Tree n Y (n+1)) :=
  (P.step v D).Safety C ∧ P.Limited C v

theorem Checks.packet [l.NeBot] (h : P.Checks C v D)
    {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ ψ : β → ℂ → ι→ℂ} {d k t e : ℕ} {p' : ℝ}
    (ho : P.Origin bg y T φ d) (hq : p < p') (hp : p ≤ (t:ℝ)) (ht : t ≤ k) (hk : k+2 ≤ d)
    (hc : ∀ᶠ x in m,Deck.Contact (k+2) (ψ x) (φ x) (T.place x).re)
    (hd : (ho.packet ψ t k).Data bg y M A B p' t e) (hg : ∀ i,hd.sight i ∈ C.active i) :
    CheckedPacket ho A p v D :=
  ⟨t,k,ψ,p',hq,hp,ht,hk,hc,h.1.checked h.2 hd hg⟩

end Profile
end Hilbert16.Flags.Layout

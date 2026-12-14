module

public import Hilbert16.Flags.ProfileOrigin
public import Hilbert16.Flags.ProfileRadius
public import Hilbert16.Flags.Zone.Preserved

@[expose] public section

/-! A uniform radius of uniqueness and arbitrary finite
orders of accuracy from sufficiently accurate requests. -/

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


variable {r s : ℕ} {δ : ℝ}

def Accurate (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B («Y»:=ι→ℂ)) (i : Fin (n+1)) (r k : ℕ) (x : β) :=
  P.Capture L bg (i.val+1) (lowerPoint i (proposed bg T x)) (T.heightPow r x) ∧
    ‖(P.regained bg T i x).2-T.ord x‖ ≤ T.heightPow k x

def Inspected (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B («Y»:=ι→ℂ)) (i : Fin (n+1)) (v : Y) (D : Tree n Y (n+1)) (y : ι→ℝ) (e : Filter β) :=
  (∃ H : Site L i (P.regained bg T i) T.place e,Active H bg (lift y)) ∧
    (P.step v D).Guarded L bg i (P.regained bg T i) T.place e ∧
    ∃ C ≥ (0:ℝ),∀ᶠ x in e,‖P.speed L bg i v (P.regained bg T i x)‖ ≤ C



def Restorable (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y : ι→ℝ) (A p : ℝ) (r : ℕ) (bounds : ℝ → ℝ := id) :=
  ∀ k : ℕ,∃ d > 0,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) («Y»:=ι→ℂ))
    (φ : β → ℂ → Y),P.Origin bg y T φ d → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ᶠ x in T.part A p i δ,P.Accurate bg T i r k x

def Revisits (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y : ι→ℝ) (A p : ℝ) (v : Y) (D : Tree n Y (n+1)) (bounds : ℝ → ℝ := id) :=
  ∃ d > 0,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) («Y»:=ι→ℂ))
    (φ : β → ℂ → Y),P.Origin bg y T φ d → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
      P.Inspected bg T i v D y (T.part A p i δ)

def Residual (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y : ι→ℝ) (A p : ℝ) (v : Y) (D : Tree n Y (n+1)) (bounds : ℝ → ℝ := id) :=
  ∀ k : ℕ,∃ d > 0,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) («Y»:=ι→ℂ))
    (φ : β → ℂ → Y),(P.step v D).Origin bg y T φ d → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ᶠ x in T.part A p i δ,‖(D.centralBranch (i.val+1)).root (P.regained bg T i x)‖ ≤ T.heightPow k x



theorem empty_accuracy (x : β) : (Profile.empty : Profile n ι).Accurate bg T i r k x := by
  refine ⟨Capture.empty,?_⟩
  have hh := (Section.empty (L:=L) (bg:=bg) (q:=i.val+1) (u:=lowerPoint i (proposed bg T x))).canonical.eq_of_nhds
  change ‖Profile.empty.restore L bg (i.val+1) _-T.ord x‖ ≤ _
  rw [hh];change ‖T.ord x-T.ord x‖ ≤ _
  rw [sub_self,norm_zero];exact pow_nonneg (abs_nonneg _) _

theorem empty_restorable {bounds : ℝ → ℝ} : (Profile.empty : Profile n ι).Restorable L bg y A p r bounds :=
  fun _ => ⟨1,one_pos,fun _ _ _ _ => .of_forall fun _ => .of_forall empty_accuracy⟩

theorem Inspected.mono {e e' : Filter β} (h : P.Inspected bg T i v D y e) (he : e' ≤ e) :
    P.Inspected bg T i v D y e' := by
  obtain ⟨⟨H,hh⟩,hg,C,hC,hs⟩ := h
  have ht : Tendsto id e' e := tendsto_id.mono_left he
  exact ⟨⟨_,reindex_active ht .rfl .rfl hh⟩,Guarded.reindex ht .rfl .rfl hg,C,hC,hs.filter_mono he⟩

end Profile
end Hilbert16.Flags.Layout

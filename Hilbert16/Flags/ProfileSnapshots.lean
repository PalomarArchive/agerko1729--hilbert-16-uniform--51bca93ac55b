module

public import Hilbert16.Flags.ProfileLanding
public import Hilbert16.Flags.SeedUniform

@[expose] public section

/-! Universal sampling of a regular profile at one finite
precision. Receding anchors are imposed only after taking the
supremum over all ways of approaching the target. -/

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


structure Snapshot (α : Type) (n : ℕ) (ι : Type) where
  anchor : α
  place : ℂ
  ray : ℂ → ι → ℂ
  path : Fin (n+1) → ℂ → ℂ
  ord : ι → ℂ

def frameAt (T : L.TargetFamily m B («Y»:=ι→ℂ)) (φ : β → ℂ → Y) (x : β) : Snapshot α n ι :=
  ⟨T.anchor x,T.place x,φ x,T.background x,T.ord x⟩

variable (P L B bg y d)
def pool : Filter (Snapshot α n ι) where
  sets := {s | ∀ {β : Type} {m : Filter β} {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → Y},
    P.Landing bg y T φ (d+1) → ∀ᶠ x in m,frameAt T φ x ∈ s}
  univ_sets := @fun _ _ _ _ _ => univ_mem
  sets_of_superset := @fun _ _ h he _ _ _ _ hφ => (h hφ).mono fun _ x => he x
  inter_sets := @fun _ _ h he _ _ _ _ hφ => (h hφ).and (he hφ)

def joint := P.pool L B bg y d ⊓ comap Snapshot.anchor l

local notation "𝓜" => P.joint L B bg y d
local notation "𝓠" => P.pool L B bg y d

def universeSample : L.TargetFamily (𝓜) B («Y»:=ι→ℂ) where
  anchor := Snapshot.anchor
  place := Snapshot.place
  far := Or.inl (tendsto_comap.mono_left inf_le_right)
  lower := by
    refine Filter.Eventually.filter_mono inf_le_left ?_
    exact @fun _ _ T _ _ => T.lower
  background := Snapshot.path
  ord := Snapshot.ord

variable {P L B bg y d}

theorem Landing.pooled (h : P.Landing bg y T φ (d+1)) : Tendsto (frameAt T φ) m (𝓠) :=
  fun _ hu => hu h

theorem joint_eventually {Q : Snapshot α n ι → Prop}
    (h : ∀ {β : Type} {m : Filter β} {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → Y},
       P.Landing bg y T φ (d+1) → ∀ᶠ x in m,Q (frameAt T φ x)) :
    ∀ᶠ x in 𝓜,Q x := by
  refine Filter.Eventually.filter_mono inf_le_left ?_
  exact @h

theorem joint_limit {E : Type} {G : Snapshot α n ι → E} {k' : Filter E}
    (h : ∀ {β : Type} {m : Filter β} {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → Y},
       P.Landing bg y T φ (d+1) → Tendsto (G ∘ frameAt T φ) m k') :
    Tendsto G (𝓜) k' := fun _ hs => joint_eventually fun hT => h hT hs

theorem universeSample_origin (hd : 0 < d) :
    P.Origin bg y (P.universeSample L B bg y d) Snapshot.ray d := by
  refine ⟨tendsto_comap.mono_left inf_le_right,joint_eventually (fun h => h.trace),?_,?_⟩
  · exact ⟨joint_eventually (fun h => h.seed.regular),joint_limit (fun h => h.seed.value),
      fun k hk he => joint_limit (fun h => h.seed.jets k hk (by omega)),
      joint_limit (fun h => h.seed.height),2,joint_eventually (fun h => seed_uniform h.seed)⟩
  refine ⟨hd,.of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  apply joint_eventually
  intro β m T φ h
  exact h.target.reach.mono fun _ ht => ⟨ht.target,ht.center,ht.speed⟩

end Profile
end Hilbert16.Flags.Layout

module

public import Hilbert16.Flags.ContactDrop
public import Hilbert16.Flags.ProfileMask
public import Hilbert16.Flags.PartDiscs

@[expose] public section

/-! A search starts from an exact real axis solution.
The ordinary target lies within the indicated Taylor
error of that solution. -/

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


structure Origin (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι → ℝ)
    (T : L.TargetFamily m B («Y»:=ι→ℂ)) (φ : β → ℂ → Y) (d : ℕ) : Prop where
  far : Tendsto T.anchor m l
  trace : ∀ᶠ x in m,∀ᶠ t : ℝ in 𝓝 (T.place x).re,P.solves (n+1) (L.jointPoint bg (T.anchor x) (t,φ x t))
  seed : Seeded m y d φ T.place T.ord
  target : T.TargetJets bg (fun x => request d (φ x) (T.place x) (T.ord x))

theorem Origin.previous (h : (P.step v D).Origin bg y T φ d) : P.Origin bg y T φ d :=
  ⟨h.far,h.trace.mono fun _ ha => ha.mono fun _ h => h.1,h.seed,h.target⟩

theorem Origin.equation (h : (P.step v D).Origin bg y T φ d) :
    ∀ᶠ x in m,∀ᶠ t : ℝ in 𝓝 (T.place x).re,D.root (L.jointPoint bg (T.anchor x) (t,φ x t)) = 0 := by
  filter_upwards [h.trace] with x hx
  filter_upwards [hx] with t ht
  simpa only [Tree.centralBranch_self] using ht.2

theorem Origin.lower (h : P.Origin bg y T φ d) (hk : 0 < k) (hd : k ≤ d) : P.Origin bg y T φ k :=
  ⟨h.far,h.trace,h.seed.lower hd,hk,.of_forall fun _ => rfl,.of_forall fun _ => rfl,h.target.reach⟩

theorem Origin.disc {r : β → ℝ} {C : ℝ} (h : P.Origin bg y T φ d)
    (hr : ∀ᶠ x in m,r x ≤ C*|(T.place x).im|^(d+3)) (v : Y) :
    P.Origin bg y (T.sweep bg v r) (φ ∘ Prod.fst) d :=
  ⟨h.far.comp discs.base,discs.base.eventually h.trace,h.seed.disc hr v,h.target.sweep v hr⟩

def proposed (bg : Fin (n+1) → (ι→ℂ) → ℂ) (T : L.TargetFamily m B («Y»:=ι→ℂ)) (x : β) :=
  L.jointPoint bg (T.anchor x) (T.place x,T.ord x)

def regained (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (T : L.TargetFamily m B («Y»:=ι→ℂ))
    (i : Fin (n+1)) (x : β) :=
  L.jointPoint bg (T.anchor x) (T.place x,P.restore L bg (i.val+1) (lowerPoint i (proposed bg T x)))

theorem regained_zero (v : Y) (x : β) : P.arc L bg i v (proposed bg T x) 0 = P.regained bg T i x := by
  rw [proposed,joint_arc,zero_smul,add_zero];rfl

theorem regained_disc (v : Y) (r : β → ℝ) :
    uncurry (fun x => P.arc L bg i v (proposed bg T x)) = P.regained bg (T.sweep bg v r) i :=
  funext fun _ => joint_arc ..

end Profile
end Hilbert16.Flags.Layout

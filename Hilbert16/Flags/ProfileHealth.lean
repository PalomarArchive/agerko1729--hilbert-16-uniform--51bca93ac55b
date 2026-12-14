module

public import Hilbert16.Flags.MaskLive
public import Hilbert16.Flags.ProfileLift

@[expose] public section

/-! A regular profile at a family of solved points. Each
canonical local solution has a holomorphic representative
with exponentially damped derivative errors. -/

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

open Implicit
variable {z : β → Point n (ι→ℂ)} {t : β → ℂ} {H : Site L i z t m}
    {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
local notation "𝒙" => lowerPoint i ∘ z
local notation "𝒛" => (fun a => ((𝒙) a,(0:ℂ)))
local notation "𝓜" => H.masks
local notation "𝓡" => P.restore L bg (i.val+1)
local notation "𝓚" => pivot L bg (i.val+1) D v 𝓡


structure Healthy (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (H : Site L i z t m) : Prop where
  localRoot : ∀ᶠ a in m,P.Section L bg (i.val+1) (lowerPoint i (z a)) (z a).2 (P.restore L bg (i.val+1))
  live : H.masks.Live (lowerPoint i ∘ z) (fun _ => P.restore L bg (i.val+1))

theorem bounded_input (h : Active H bg c) : ExpBound m (𝓜).V (𝒙) := by
  have he : (𝓜).Live (𝒙) (fun _ => reset L i bg) := ⟨_,h.reset⟩
  refine he.bound.of_le ?_
  filter_upwards [h.exacts] with a ha
  exact (congrArg norm (reset_here ha)).ge

theorem Healthy.empty (h : Active H bg c) : (Profile.empty : Profile n ι).Healthy bg H := by
  have hu (a : β) := Section.empty (L:=L) (bg:=bg) (q:=i.val+1) (u:=(𝒙) a)
  refine ⟨.of_forall fun a => (hu a).congr (hu a).canonical,?_⟩
  let π := ContinuousLinearMap.snd ℂ (Fin (n+1) → ℂ) Y
  have ht := Masks.Live.linear (x:=(𝒙)) π ((bounded_input h).of_le (.of_forall fun a => norm_snd_le ((𝒙) a)))
  exact ht.congr (.of_forall fun a => (hu a).canonical.symm)

theorem shift_live (h : Active H bg c) (v : Y) : (𝓜).Live 𝒛 (fun _ => uncurry (shift v)) := by
  let A := ContinuousLinearMap.fst ℂ X ℂ + (ContinuousLinearMap.snd ℂ X ℂ).smulRight (0,v)
  have ha : (A : _ → _) = uncurry (shift v) := by
    funext p;change p.1+p.2 • (0,v) = _;ext <;> simp [uncurry,shift]
  rw [← ha]
  refine Masks.Live.linear A ((bounded_input h).of_le (.of_forall fun a => ?_))
  change ‖A ((𝒙) a,0)‖ ≤ ‖(𝒙) a‖
  rw [ha];simp [shift]

theorem Healthy.perturb (hp : P.Healthy bg H) (h : Active H bg c) (v : Y) :
    (𝓜).Live 𝒛 (fun _ p => 𝓡 (shift v p.1 p.2)) := by
  have he : 𝒙 =ᶠ[m] Reexpansion.read (fun _ => uncurry (shift v)) 𝒛 := by
    exact .of_forall fun a => by simp [Reexpansion.read,shift]
  exact (hp.live.shift he).comp (shift_live h v)

end Profile
end Hilbert16.Flags.Layout

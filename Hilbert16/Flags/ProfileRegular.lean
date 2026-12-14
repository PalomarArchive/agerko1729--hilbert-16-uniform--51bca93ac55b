module

public import Hilbert16.Flags.ArcJacobian
public import Hilbert16.Flags.ProfilePull

@[expose] public section

/-! Regularity of all simultaneous roots from the formal
slopes and ambient row samples alone. The velocity
comparison needs no estimates off the solved inputs. -/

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


theorem Healthy.arc_zero (hp : P.Healthy bg H) (h : Active H bg c) (v : Y) :
    ∀ᶠ a in m,P.arc L bg i v (z a) 0 = z a := by
  filter_upwards [hp.localRoot,h.exacts] with a ha he
  rw [arc,show shift v (lowerPoint i (z a)) 0 = lowerPoint i (z a) by simp [shift],ha.base]
  exact he.fixed

theorem Healthy.captured_zero (hp : P.Healthy bg H) (v : Y) :
    P.Captured L bg i v z (Filter.map (fun a => (a,(0:ℂ))) m) := by
  change ∀ᶠ a in m,∃ r,P.Capture L bg (i.val+1) (shift v (lowerPoint i (z a)) 0) r
  filter_upwards [hp.localRoot] with a ha
  rw [show shift v (lowerPoint i (z a)) 0 = lowerPoint i (z a) by simp [shift]]
  exact ⟨0,ha.capture⟩

theorem Guarded.healthy (hg : P.Guarded L bg i z t m) (h : Active H bg c)
    (hs : ∀ᶠ a in m,P.solves (i.val+1) (z a)) : P.Healthy bg H := by
  induction P generalizing β with
  | empty => exact Healthy.empty h
  | step P v D ih =>
    obtain ⟨hg,⟨S,hS⟩,d,W,hW⟩ := hg
    have ht : ∀ᶠ a in m,P.solves (i.val+1) (z a) := hs.mono fun _ h => h.1
    have hp := ih hg h ht
    let g := fun a : β => (a,(0:ℂ))
    let e := Filter.map g m
    let γ := fun a => P.arc L bg i v (z a)
    have hf : Tendsto Prod.fst e m := by
      change Tendsto _ (Filter.map g m) m
      rw [tendsto_map'_iff];exact tendsto_id
    have he : z ∘ Prod.fst =ᶠ[e] uncurry γ := (hp.arc_zero h v).mono fun _ h => h.symm
    let J := reindex_site hf he (u':=t ∘ Prod.fst) .rfl H
    have hJ : Active J bg c := reindex_active hf he .rfl h
    have hg' := Guarded.reindex hf he (u':=t ∘ Prod.fst) .rfl hg
    have hs' := reindex_samples hf he (u':=t ∘ Prod.fst) .rfl hS
    have ht' : ∀ᶠ a in e,P.solves (i.val+1) (uncurry γ a) := by
      filter_upwards [hf.eventually ht,he] with a ha he;rw [← he];exact ha
    have hp' := ih hg' hJ ht'
    have hu := (hp.captured_zero v).jacobian hp' hJ hg' hs'
    have hc : ∀ᶠ a in e,P.slope L bg v D i (uncurry γ a) ∈ W.domain := by
      filter_upwards [hf.eventually hW,he] with a ha he;rw [← he];exact ha.1
    have hv := (tendsto_map : Tendsto g m e).eventually (W.apply hc hu)
    exact hp.advance h hS (hs.mono fun _ h => h.2) (hv.mono fun _ h => h.2.1)
      (ExpBound.bounded H.large (hv.mono fun _ h => h.2.2))

end Profile
end Hilbert16.Flags.Layout

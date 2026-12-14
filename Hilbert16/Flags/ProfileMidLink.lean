module

public import Hilbert16.Flags.ProfileLink

@[expose] public section

/-! At a positive layer the previous projected motion
acts on the whole segment. Its costs are negligible relative to
the parent height. -/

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
local notation "Γ" => (fun x => P.swing L bg i v (j.after x))
local notation "Δ" => (fun x => stride F (j.before x) (j.after x))
local notation "γ" => (fun x => P.arc L bg (prev i) v (j.after x))
local notation "W" => (j.phase ∘ Prod.fst)

variable {t : j.ι × ℂ → ℂ} {H : Site L (prev i) (uncurry (fun x => P.arc L bg (prev i) v (j.after x))) t e}
local notation "V" => (Complex.re ∘ W)

theorem ChordTest.intermediate (hi : i ≠ 0) (hr : (T).Regular L bg C J)
    (h0 : (fun x => γ x 0) =ᶠ[j.l] j.after)
    (hch : Tendsto (insertChord 0 Δ) (zone j.l) e) (he : Tendsto Prod.fst e j.l)
    (hc : P.Captured L bg (prev i) v j.after e)
    (ha : Active H bg (lift y)) (hg : P.Guarded L bg (prev i) (uncurry γ) t e)
    (hu : H.masks.Surplus V) (hv : CostsLess e H.masks.V V)
    (hs : ∀ f ∈ C.panel.fields i.val,∃ S,samples L (prev i) (uncurry γ) t bg f S e)
    (ht : Tendsto ((T).partialRow L bg D i.val ∘ uncurry γ) e (𝓝 ((T).partialTip D (lift y)))) :
    P.ChordTest C J v D F i j := by
  have hv' : (prev i).val+1=i.val := by
    have hw : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp only [prev];omega
  have hh : (T).OnDisc C j H := by
    refine ⟨fun d _ => hc.follows (hc.healthy ha hg) ha hg (j.large.comp he) hu hv.bound d,?_⟩
    rwa [hv']
  have hd := hh.trial hr hv
  rw [hv'] at hd
  unfold ChordTest
  simp only [swing,ite_eq_right hi]
  exact ⟨h0,e,hch,hd,ht⟩

end Profile
end Hilbert16.Flags.Layout

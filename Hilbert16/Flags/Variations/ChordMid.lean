module

public import Hilbert16.Flags.ProfileMidLink
public import Hilbert16.Flags.Variations.ChordEdge
public import Hilbert16.Flags.Variations.ViewsRefine

@[expose] public section

/-! All derivatives required along the lower trial arc follow
from registration of an adjacent moving chord. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
attribute [local irreducible] sampleBorder

namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {F : (ι→ℂ) →L[ℂ] ℂ} {j k : Junction n (ι→ℂ)}
  {D : Tree n (ι→ℂ) (n+1)} {R : L.Register bg y} {J : Set (ι→ℂ)}
  [l.NeBot] (hc : L.FreezeContext M y bg)
local notation "Δ" => (fun x => stride F (j.before x) (j.after x))
local notation "Γ" => (fun x => P.swing L bg i v (j.after x))
local notation "𝒢" => (fun x => P.arc L bg i v (j.before x))

local notation "γ" => (fun x => P.arc L bg (prev i) v (j.after x))
local notation "u" => (P.chordBefore L bg i v F j)
local notation "w" => (P.chordAfter L bg i v F j)
local notation "m₀" => (map (insertChord 0 Δ) (zone j.l))
local notation "m₁" => (map (insertChord (-Δ) Δ) (zone j.l))
local notation "V" => (re ∘ j.phase ∘ Prod.fst)
local notation "T" => (P.motion L bg v)
variable (hl : R.Linked) (ho : R.Watches hc) (hi : i ≠ 0)
include hc hl ho hi

theorem ChordTest.projected (hr : (T).Regular L bg R J) (hs : P.Safety R)
    (h0 : (fun x => γ x 0) =ᶠ[j.l] j.after) (hγ : P.Captured L bg (prev i) v j.after m₀)
    (hk : k ∈ R.edge i.val) (hw : map w (zone j.l) ≤ map k.after k.l)
    (hb : ∃ C,∀ᶠ x in zone j.l,|height i (w x)-(j.phase x.1).re| ≤ C)
    (E : (T).Derivative L bg D R J) (ht : R.Limits E.tree (E.tree.centerValue (lift y))) :
    P.ChordTest R J v D F i j := by
  have hp : (prev i).val+1=i.val := by
    have hw : i.val≠0 := fun h => hi (Fin.ext h)
    simp only [prev];omega
  have hm : Tendsto Prod.fst m₀ j.l := fun _ h => tendsto_fst.eventually h
  have hv : Tendsto V m₀ atTop := j.large.comp hm
  have he : uncurry γ ∘ insertChord 0 Δ = w := by
    simpa only [swing,ite_eq_right hi] using P.chordEdge_after L bg i v F j
  have hn : map (uncurry γ) m₀ ≤ map k.after k.l := by
    rw [map_map,he];exact hw
  have hvw := Register.views_lower hc hl ho hk hp hn
  have ha : ∃ C,∀ᶠ x in m₀,|(height i ∘ uncurry γ) x-V x| ≤ C := by
    obtain ⟨C,h⟩ := hb
    rw [← he] at h
    exact ⟨C,eventually_map.mpr h⟩
  obtain ⟨H,hH,hu,_,hc'⟩ := hvw.costs_of_close hc hv ha
  have hf := hvw.formulas
  rw [hp] at hf
  have ht' := ht.edge i i.isLt k hk
  rw [E.tip,E.rows i.val i.isLt.le] at ht'
  refine ChordTest.intermediate hi hr h0 tendsto_map hm hγ hH (hvw.guarded P hs)
    hu (hc' (by omega)) hf ?_
  exact fun s hs => hn (show (T).partialRow L bg D i.val ⁻¹' s ∈ map k.after k.l from ht' hs)

end Profile
end Hilbert16.Flags.Layout

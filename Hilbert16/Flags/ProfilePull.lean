module

public import Hilbert16.Flags.ProfileGuard

@[expose] public section

/-! Changing the index family and replacing the prepared
inputs by eventually identical ones. -/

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


variable {κ : Type} {e : Filter κ} {a : κ → β} {w : κ → Point n (ι→ℂ)} {u' : κ → ℂ}
    (ha : Tendsto a e m) (hw : z ∘ a =ᶠ[e] w) (hu : t ∘ a =ᶠ[e] u')
include ha hw hu

omit [Fintype ι] in
theorem reindex_site (H : Site L i z t m) : Site L i w u' e := by
  constructor
  · apply (H.large.comp ha).congr'
    filter_upwards [hw,hu] with b hb hu
    change z (a b) = _ at hb
    change t (a b) = _ at hu
    simp only [comp_apply,Response.cost,hb,hu]
  intro C
  filter_upwards [hw,hu,ha.eventually (H.cover C)] with b hb hu hh
  exact hb ▸ hu ▸ hh

theorem reindex_active (h : Active H bg c) : Active (reindex_site ha hw hu H) bg c := by
  refine ⟨?_,fun j hj => ?_,(h.base.comp ha).congr' (hw.fun_comp Prod.snd),h.analytic⟩
  · filter_upwards [hw,ha.eventually h.exacts] with b hb hh;exact hb ▸ hh
  obtain ⟨C,hc⟩ := h.scales j hj
  refine ⟨C,?_⟩
  filter_upwards [hw,hu,ha.eventually hc] with b hb hu hh
  change ‖(z (a b)).1 j‖ ≤ Real.exp (C*(1+((z (a b)).1 i).re+costHeight i (t (a b)))) at hh
  change ‖(w b).1 j‖ ≤ Real.exp (C*(1+((w b).1 i).re+costHeight i (u' b)))
  exact hb ▸ hu ▸ hh

theorem reindex_samples {F : Point n (ι→ℂ) → ℂ} (hf : samples L i z t bg F S m) : samples L i w u' bg F S e := by
  intro N
  obtain ⟨r,hr,C,h⟩ := hf N
  refine ⟨r,hr,C,?_⟩
  filter_upwards [hw,hu,ha.eventually h] with b hb hu hh
  exact hb ▸ hu ▸ hh

theorem Guarded.reindex (hg : P.Guarded L bg i z t m) : P.Guarded L bg i w u' e := by
  refine Each.mono hg ?_
  rintro Q d E ⟨⟨F,hF⟩,j,W,hW⟩
  refine ⟨⟨F,reindex_samples ha hw hu hF⟩,j,W,?_⟩
  filter_upwards [hw,ha.eventually hW] with b hb hh
  exact hb ▸ hh

end Profile
end Hilbert16.Flags.Layout

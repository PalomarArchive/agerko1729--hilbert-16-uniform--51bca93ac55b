module

public import Hilbert16.Flags.ProfileGuard
public import Hilbert16.Flags.ProfileProjection
public import Hilbert16.Flags.GradePrice

@[expose] public section

/-! The costs of all projected velocities follow from
preparation of the individual equations and lower bounds
for their slopes on the successive profiles. -/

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


open Spectrum Grade GraphTangent
variable {Z : β → ℂ} (hz : Tendsto (Complex.re ∘ Z) m atTop)
    (hc : CostsAtMost m H.masks.V (Complex.re ∘ Z))
local notation "G" => valueGrade hz

theorem sample_bound (h : Active H bg c) {F : Point n (ι→ℂ) → ℂ}
    (hf : samples L i z t bg F S m) : ExpBound m (𝓜).V (F ∘ z) := by
  obtain ⟨hs,he⟩ := H.equivalent.mp hf
  have ha : (𝓜).Live (𝒙) (fun _ => S.live) := ⟨_,hs⟩
  refine ha.bound.of_le ?_
  filter_upwards [he,h.exacts] with a he ha
  exact (congrArg norm (he.self_of_nhds _ ha rfl)).le

include hc in
theorem prices_readings (h : Active H bg c)
    (hf : samples L i z t bg (D.centralBranch (i.val+1)).root S m) (j : ι) :
    (G).Priced (readings L bg D i.val z j) :=
  (hc.growth H.large (sample_bound h (h.sense (0,Pi.single j 1) hf))).priced hz

include hc in
theorem Guarded.prices (hp : P.Guarded L bg i z t m) (h : Active H bg c) :
    ∀ w j,(G).Priced ((P.motion L bg w).velocities i.val z j) := by
  induction P with
  | empty => exact fun w j => ⟨0,Rate.const hz (w j)⟩
  | step P v D ih =>
    obtain ⟨hg,⟨S,hs⟩,a,W,hW⟩ := hp
    have hu : (G).Priced ((P.motion L bg v).partialRow L bg D (i.val+1) ∘ z)⁻¹ :=
      (ExpBound.bounded hz (safe_bounded hW).2).priced hz
    intro w j
    rw [motion,constrain_velocities]
    exact Priced.restrict (ih hg w) (ih hg v) (prices_readings hz hc h hs) hu j

include hc in
theorem Guarded.shell {e : ι → β → ℂ} (hp : P.Guarded L bg i z t m) (h : Active H bg c)
    (he : P.Each fun _ _ D => dot e (readings L bg D i.val z) ∈ (G).flat) :
    P.OnShell L bg i.val z hz e := by
  induction P with
  | empty => trivial
  | step P v D ih =>
    obtain ⟨hg,⟨S,hs⟩,a,W,hW⟩ := hp
    obtain ⟨hn,hu⟩ := safe_bounded hW
    exact ⟨ih hg he.1,hn,(ExpBound.bounded hz hu).priced hz,
      Guarded.prices hz hc hg h v,prices_readings hz hc h hs,he.2⟩

end Profile
end Hilbert16.Flags.Layout

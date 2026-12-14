module

public import Hilbert16.Flags.Intrinsic.RawDiagonal
public import Hilbert16.Flags.ProfileSaved
public import Hilbert16.Flags.ProfileAtom
public import Hilbert16.Flags.VelocityFront

@[expose] public section

/-! The initial gate records ordinary coordinate functions
and the derivatives of the scales. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
attribute [local irreducible] Moving.points sampleBorder
local notation "Y" => (ι→ℂ)
local notation "b" => P.ordinary L bg
local notation "G" => rawGate L bg y P g b
local notation "R" => rawTriple L bg y P g b

open scoped Classical

theorem Readiness.saved_empty [l.NeBot] (h : Readiness L bg y .empty starts M) : h.Saved := by
  let J : Set Y := {w | ∀ j,L.dep j → AnalyticAt ℂ (bg j) w}
  have hJ : J ∈ 𝓝 (lift y) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : L.dep j
    · exact ((h.context.analytic j hj).eventually_analyticAt).mono fun _ hu _ => hu
    exact .of_forall fun _ he => (hj he).elim
  obtain ⟨t,ht⟩ := (rawTriple_first (L:=L) (bg:=bg) (y:=y) M).exists
  have he : (h.gate t).Fewer (Register.first L M bg y) := Register.Fewer.observed_first h.context ht
  refine ⟨J,by rwa [Profile.empty_ordinary,preimage_id_eq],t,Profile.empty_valid ?_,⟨?_,trivial⟩,trivial⟩
  · intro q hq k
    obtain ⟨U,hU,hp,hr⟩ := Register.velocity hq (0,Pi.single k 1) (top hq) h.context hJ
      (fun j hj _ hw => hw j hj) le_rfl
    exact ⟨U,he.fits hU,hp,hr⟩
  intro j
  exact ⟨_,he.fits (Profile.axisTree_first h.context hJ),Profile.axisTree_coord⟩

end Hilbert16.Flags.RealProfile

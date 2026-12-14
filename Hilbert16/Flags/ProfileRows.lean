module

public import Hilbert16.Flags.ProjectSlope
public import Hilbert16.Flags.SlopeRate

@[expose] public section

/-! A sequence of independent scalar constraints in the
ambient ordinary slots. A later solve does not change
any of the earlier equations. -/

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
open GraphTangent
inductive Profile (n : ℕ) (ι : Type) where
  | empty
  | step (old : Profile n ι) (dir : ι → ℂ) (eqn : Tree n (ι→ℂ) (n+1))

namespace Profile
variable (L bg)

def motion : Profile n ι → (ι → ℂ) → GraphTangent n ι
  | .empty,w => ⟨fun _ => w,fun _ j _ => w j⟩
  | .step P v D,w => (motion P w).constrain L bg (motion P v) D

def solves (q : ℕ) (x : X) : Profile n ι → Prop
  | .empty => True
  | .step P _ D => solves q x P ∧ (D.centralBranch q).root x = 0

def offsets : Profile n ι → Set (ι → ℂ)
  | .empty => {0}
  | .step P v _ => {w | ∃ c : ℂ,w-c • v ∈ offsets P}

def valid (P : Profile n ι) (C : L.Register bg y) (J : Set (ι→ℂ)) :=
  Charged L bg C J ∧ ∀ w,(P.motion L bg w).Regular L bg C J

variable {L bg} {C R : L.Register bg y} {J K : Set (ι→ℂ)}
    {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}

theorem empty_valid (h : Charged L bg C J) : empty.valid L bg C J := by
  refine ⟨h,fun w => ⟨fun _ _ => analyticAt_const,fun q _ j => ?_⟩⟩
  exact ⟨_,Panels.Fits.constant _,Panels.PositiveRow.constant _,Panels.constant_root (w j)⟩

theorem valid.step (h : P.valid L bg C J) (hd : C.panel.Fits J D) (hc : D.Clean) (hk : K ⊆ J)
    (hu : ∀ w,C.panel.Differentiates J ((P.motion L bg w).sense L bg) (P.motion L bg w).atTip (n+1))
    (hi : (P.motion L bg v).UnitSlopes L bg D C J)
    (ht : ∀ q ≤ n+1,C.panel.Transports R.panel J K q) : (P.step v D).valid L bg R K := by
  have hp (w) := (GraphTangent.derivative (hu w) hd hc).some.slopes
  exact ⟨h.1.transfer ht,fun w => (h.2 w).constrain (h.2 v) (hp w) (hp v) hi hk ht⟩

end Profile
end Hilbert16.Flags.Layout

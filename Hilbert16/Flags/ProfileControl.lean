module

public import Hilbert16.Flags.ProfileCoordinate

@[expose] public section

/-! A finite certificate of regularity on the active regions.
Only the central branches of a finite list of trees enter. -/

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

open DiscEstimate
variable {J K : Set (ι→ℂ)} {C H : L.Register bg y} {j : ι} {E : Tree n (ι→ℂ) (n+1)}
    {a : ℂ} {W : Window a} {S : Set ℂ} {ξ : Sight L bg y i}
local notation "𝒟" => Tree.root (D.centralBranch (i.val+1))
local notation "δs" => (𝓝[>] (0:ℝ))
local notation "𝒥" => Tree.branch_fits

theorem inside_test (h : C.Inside S D) (hs : ξ ∈ C.active i) :
    ∀ᶠ δ in δs,∀ᶠ x in ξ.region δ,𝒟 (ξ.point x) ∈ S := by
  have ht := (GraphTangent.inside_branch h i.isLt).1 i rfl ξ hs
  filter_upwards [ht] with δ hδ
  obtain ⟨_,hK,_,hK'⟩ := hδ
  exact hK'.mono fun _ h => hK h

def SafeAt (P : Profile n ι) (C : L.Register bg y) (v : Y) (D : Tree n Y (n+1)) :=
  ∀ i,∀ ξ ∈ C.active i,∀ᶠ δ in δs,
    (∃ S,samples L i ξ.point ξ.place bg (D.centralBranch (i.val+1)).root S (ξ.region δ)) ∧
      ∃ a,∃ W : Window a,∀ᶠ x in ξ.region δ,P.slope L bg v D i (ξ.point x) ∈ safe W

theorem safeAt_of_derivative (hd : C.panel.Fits J D) (A : (P.motion L bg v).Derivative L bg D H K)
    (hh : C.Inside (safe W) A.tree) : P.SafeAt C v D := by
  intro i ξ hs
  have hf := C.fields_at.mp (Tree.branch_fits hd i.isLt).root ξ hs
  have ht := inside_test hh hs
  rw [A.rows _ i.isLt] at ht
  exact hf.and (ht.mono fun _ hv => ⟨_,W,hv⟩)

def Safety (P : Profile n ι) (C : L.Register bg y) :=
  P.Each fun Q w U => Q.SafeAt C w U

theorem Safety.guarded (h : P.Safety C) (hs : ξ ∈ C.active i) :
    ∀ᶠ δ in δs,P.Guarded L bg i ξ.point ξ.place (ξ.region δ) := by
  induction P with
  | empty => exact .of_forall fun _ => trivial
  | step Q w U ih => exact (ih h.1).and (h.2 i ξ hs)

def Limited (P : Profile n ι) (C : L.Register bg y) (v : Y) :=
  ∃ M ≥ (0:ℝ),∀ i,∀ ξ ∈ C.active i,∀ᶠ δ in δs,∀ᶠ x in ξ.region δ,‖P.speed L bg i v (ξ.point x)‖ ≤ M

theorem limited_of_derivatives {U : ι → Tree n (ι→ℂ) (n+1)}
    (hc : ∀ j,Coordinate (U j) j) (A : ∀ j,(P.motion L bg v).Derivative L bg (U j) H K)
    (hh : ∀ j,C.Inside {z | ‖z‖ < M} (A j).tree) (hm : 0 ≤ M) : P.Limited C v := by
  refine ⟨M,hm,fun i ξ hs => ?_⟩
  have ht := eventually_all.mpr (fun j => inside_test (hh j) hs)
  filter_upwards [ht] with δ hδ
  filter_upwards [eventually_all.mpr hδ] with x hx
  refine (pi_norm_le_iff_of_nonneg hm).mpr fun j => ?_
  rw [← (hc j).velocity (A j)]
  exact (hx j).le

end Profile
end Hilbert16.Flags.Layout

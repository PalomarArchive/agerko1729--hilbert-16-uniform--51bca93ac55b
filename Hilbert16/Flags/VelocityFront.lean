module

public import Hilbert16.Flags.GraphTangent
public import Hilbert16.Flags.PositiveRing
public import Hilbert16.Flags.FirstRegister

@[expose] public section

/-! A dependent scale can only involve earlier scales.
The expansion of its velocity in its own row therefore
has no negative exponent, even if lower rows do. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ

open Panels
open scoped Classical
variable {q : ℕ} (h : q+1 ≤ n+1) (L bg)
    (v : Point n (ι→ℂ)) (j : Fin (n+1))

omit [Fintype ι] in
theorem scaleAtom_front (hj : j.val ≤ q) (hd : L.dep j) :
    PositiveRow (L.scaleAtom bg h j) := by
  have he : (L.velocityExponent h j).head = 0 := by
    change -L.coeff j (down h 0) = 0
    have hu : L.coeff j (down h 0) = 0 := by
      by_contra ht
      have hv := (L.coeff_le_child ht).trans_lt (L.child_lt hd)
      change (down h 0).val < j.val at hv
      simp only [down_val,Fin.val_zero] at hv
      omega
    rw [hu,neg_zero]
  rintro _ ⟨_,rfl⟩
  exact he.ge

theorem velocityTree_front (hj : j.val ≤ q) :
    PositiveRow (L.velocityTree bg v h j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [velocityTree]
    split
    · rename_i hd
      refine (L.scaleAtom_front bg h j hj hd).product (PositiveRow.sum _ ?_)
      intro t _
      cases t
      · exact .of_clean (Tree.clean_atom _ le_rfl _)
      refine PositiveRow.sum _ fun k _ => (PositiveRow.of_clean (Tree.clean_atom _ le_rfl _)).product ?_
      split
      · rename_i hh;exact ih k hh (by omega)
      exact .of_clean Tree.clean_zero
    exact .of_clean (Tree.clean_atom _ le_rfl _)

variable {L bg}

theorem Register.velocity [l.NeBot] {J : Set (ι→ℂ)} (hc : L.FreezeContext M y bg) (hJ : J ∈ 𝓝 (lift y))
    (hg : ∀ k,L.dep k → AnalyticOnNhd ℂ (bg k) J) (hj : j.val ≤ q) :
    (L.velocityTree bg v h j).root ∈ (Register.first L M bg y).panel.uncharged J (q+1) :=
  ⟨_,((L.velocityTree_built bg v h hg j).targetTree hc hJ).register,L.velocityTree_front bg h v j hj,rfl⟩

end Hilbert16.Flags.Layout

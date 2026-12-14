module

public import Hilbert16.Flags.FiniteEuler
public import Hilbert16.Flags.PanelRing

@[expose] public section

/-! The phase velocity at the upper input has its own expansion.
Consequently differentiation produces a convolution at the
current level, even for a single scalar direction. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
local notation "U" => Complex.re ∘ W

local notation "Ω" => Point n Y → ℂ
variable (D E : Tree n Y (q+1)) (H : ℝ → Ω)
def eulerTerm (D : Tree n Y (q+1)) (t : ℝ) : Ω := fun z => -(t:ℂ) * (D.next t).root z
def eulerCoeff (v : ℝ) := ∑ a ∈ D.support.pairs E.support v,eulerTerm D a.1 * (E.next a.2).root
def incomingTerm (y : X → Point n Y) (W : X → ℂ) (H : ℝ → Ω) (t : ℝ) := weight W (-t) * (H t ∘ y)

theorem incoming_euler (v : ℝ) :
    incomingTerm y W (D.eulerCoeff E) v = ∑ a ∈ D.support.pairs E.support v,
      incomingTerm y W D.eulerTerm a.1 * crossingTerm y W E a.2 := by
  have he : D.eulerCoeff E v ∘ y = ∑ a ∈ D.support.pairs E.support v,
      (D.eulerTerm a.1 ∘ y) * ((E.next a.2).root ∘ y) := by
    ext; simp [eulerCoeff]
  unfold incomingTerm crossingTerm
  rw [he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← ((D.support.mem_pairs E.support).mp ht).2.2,neg_add,← weight_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem eulerCentre (hd : 0 ∈ lowerBounds D.support.set) (he : 0 ∈ lowerBounds E.support.set) :
    D.eulerCoeff E 0 = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  obtain ⟨h₁,h₂,h₃⟩ := (D.support.mem_pairs E.support).mp ht
  have h : t.1 = 0 := by linarith [hd h₁,he h₂]
  ext; simp [eulerTerm,h]

variable {D E}

theorem Crossing.euler (h : Crossing x y W l D) (k : Crossing x y W l E)
    (he : 0 ∈ lowerBounds E.support.set) (hv : ∀ᶠ u in l,0 ≤ (W u).re) (d : ℝ) :
    Expansion.Estimate l U
      ((∑ t ∈ D.support.cut d,incomingTerm y W D.eulerTerm t) * (E.root ∘ x) -
        ∑ v ∈ (D.support.plus E.support).cut d,incomingTerm y W (D.eulerCoeff E) v) d := by
  have ho : Support.Orders l U D.support (incomingTerm y W D.eulerTerm) := by
    intro t ht c hc
    have hm := Support.Transitions.orders h hv t ht c hc
    have h₁ : incomingTerm y W D.eulerTerm t = (fun _ : X => -(t:ℂ)) * crossingTerm y W D t := by
      ext; simp only [incomingTerm,eulerTerm,crossingTerm,Pi.mul_apply,comp_apply,mul_left_comm]
    rw [h₁]
    exact hm.mul_bounded (.of_forall fun _ => show ‖-(t:ℂ)‖ ≤ ‖-(t:ℂ)‖ from le_rfl)
  have ht := ho.product_partial k hv he d
  rw [Support.below,Finset.sum_biUnion (D.support.disjoint E.support d)] at ht
  simp only [incoming_euler]
  exact ht

end Hilbert16.Transfer.Tree

module

public import Hilbert16.Transfer.Freeze.Weight

@[expose] public section

/-! Uniform threshold certificates for arbitrary monomials
with analytic ordinary coefficients. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K : ℝ}

open Generated
variable {q : ℕ} {M : ℝ}

lemma raw_charge (h : q+1 ≤ n+1) (a : Exponent (q+1)) (z : Point n Y) :
    charge (rawStack h) a z = affineValue (extend h a) (fun _ => 0) z := by
  rw [affineValue,add_zero]
  have h₀ : charge (rawStack h) a z = ∑ j ∈ Finset.Iic (top h),(extend h a j:ℂ)*z.1 j := by
    refine Finset.sum_bij (fun u _ => down h u) (fun u _ => Finset.mem_Iic.mpr (down_le _ u)) ?_ ?_ ?_
    · intro u _ v _ he
      have ht := congrArg Fin.val he
      simp only [down_val] at ht
      exact Fin.ext (by omega)
    · intro j hj
      obtain ⟨u,hu⟩ := down_exists h (Finset.mem_Iic.mp hj)
      exact ⟨u,Finset.mem_univ _,hu⟩
    intro u _
    rw [extend_down]
    exact Complex.real_smul
  rw [h₀]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have ht : extend h a j = 0 := by_contra fun hn => hj (Finset.mem_Iic.mpr (extend_le h a hn))
  simp [ht]

lemma raw_weight (h : q+1 ≤ n+1) (a : Exponent (q+1)) :
    character (rawStack (Y := Y) h) (.ofAdd a) = Expansion.weight (affineValue (extend h a) (fun _ => 0)) (-1) := by
  funext z
  change Complex.exp (-charge _ _ z) = _
  simp [raw_charge,Expansion.weight]

lemma raw_lower (h : q+1 ≤ n+1) (a : Exponent (q+1)) (z : Point n Y) :
    character (rawStack h) (.ofAdd a) (lowerPoint (top h) z) = character (rawStack h) (.ofAdd a) z := by
  simp only [raw_weight,Expansion.weight,affine_lower (fun _ hx => extend_le h a hx)]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}

variable [IsScalarTower ℝ ℂ Y] {g : Y → ℂ}

lemma FreezingOn.ordinary (hg : AnalyticOnNhd ℂ g J) : L.FreezingOn M bg J i (g ∘ Prod.snd) := by
  refine FreezingOn.of_halo (G := g ∘ Prod.snd) (fun _ _ => rfl) ?_
  intro β m _ A B U p T ord K _ ho
  refine .of_forall fun e => ?_
  obtain ⟨C,hC⟩ := ho.halo_ord_bound i e hg
  refine ⟨|C|,?_⟩
  filter_upwards [hC,(T.halo_large ord i e).eventually_ge_atTop 0] with v hv hh
  exact ⟨hv.1.comp_of_eq analyticAt_snd rfl,hv.2.trans (jet_const_cost (le_add_of_nonneg_right hh) C)⟩

lemma FreezingOn.character (hM : 0 < M) (h : q+1 ≤ n+1) (a : Exponent (q+1)) :
    L.FreezingOn M bg J (top h) (Generated.character (rawStack h) (.ofAdd a)) := by
  rw [raw_weight]
  exact affine_weight hM (fun _ hx => extend_le h a hx) analyticOnNhd_const _

theorem FreezingOnTree.atom (hM : 0 < M) (h : q ≤ n+1) (a : Exponent q)
    (hg : AnalyticOnNhd ℂ g J) : L.FreezingOnTree M bg J (Tree.atom h a g) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨(FreezingOn.character hM h a).mul (.ordinary hg),fun t => ?_⟩
    rw [Tree.atom_next]
    split
    · exact ih _ _
    exact zero _

end Hilbert16.Flags.Layout

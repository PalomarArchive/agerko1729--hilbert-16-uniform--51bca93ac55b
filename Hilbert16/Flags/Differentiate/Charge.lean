module

public import Hilbert16.Flags.DependentTangent
public import Hilbert16.Flags.Atom

@[expose] public section

/-! Encode a dependent scale by a single exponential in the
strictly lower coordinates. This leaves the transition index
unchanged when a derivative hits the scale in the weight. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (v : Point n Y) {J : Set Y}

def velocityExponent (h : q ≤ n+1) (j : Fin (n+1)) : Exponent q :=
  toLex fun u => -L.coeff j (down h u)

def scaleAtom (h : q ≤ n+1) (j : Fin (n+1)) := Tree.atom h (L.velocityExponent h j) (Complex.exp ∘ bg j)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma velocity_charge (h : q ≤ n+1) (j : Fin (n+1)) (hj : j.val ≤ q) (hd : L.dep j) (w : Point n Y) :
    -charge (fun k (z : Point n Y) => z.1 (down h k)) (L.velocityExponent h j) w =
      ∑ k,(L.coeff j k : ℂ)*w.1 k := by
  cases q with
  | zero => have ht := L.child_lt hd; omega
  | succ q =>
    have he : -charge (fun k (z : Point n Y) => z.1 (down h k)) (L.velocityExponent h j) w =
        ∑ k ∈ Finset.Iic (top h),(L.coeff j k : ℂ)*w.1 k := by
      rw [charge,← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun u _ => down h u) (fun u _ => Finset.mem_Iic.mpr (down_le h u)) ?_ ?_ ?_
      · intro u _ v _ he
        have ht := congrArg Fin.val he
        simp only [down_val] at ht
        exact Fin.ext (by omega)
      · intro k hk
        obtain ⟨u,hu⟩ := down_exists h (Finset.mem_Iic.mp hk)
        exact ⟨u,Finset.mem_univ _,hu⟩
      intro u _
      change -((-L.coeff j (down h u)) • w.1 (down h u)) = _
      simp [Complex.real_smul]
    rw [he]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    have hz : L.coeff j k = 0 := by
      by_contra hn
      have ht := (L.coeff_le_child hn).trans_lt (L.child_lt hd)
      apply hk
      apply Finset.mem_Iic.mpr
      change k.val ≤ q
      omega
    simp [hz]

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma scaleAtom_read (h : q ≤ n+1) {j : Fin (n+1)} (hj : j.val ≤ q) (hd : L.dep j) {w : Point n Y}
    (hw : L.Balanced bg w) : (L.scaleAtom bg h j).root w = w.1 j := by
  rw [scaleAtom,Tree.atom_root,Tree.atomFn]
  change Complex.exp (-charge _ (L.velocityExponent h j) w) * Complex.exp (bg j w.2) = _
  rw [L.velocity_charge h j hj hd,← Complex.exp_add]
  exact (hw j hd).symm

end Hilbert16.Flags.Layout

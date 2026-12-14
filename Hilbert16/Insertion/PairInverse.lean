module

public import Hilbert16.Insertion.PairProduct

@[expose] public section

/-! Inversion reverses the weight and leaves the relative
accuracy unchanged at every derivative order. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit
variable {V E F G : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type*} {l : Filter ι} {x y : ι → V} {U : ι → ℝ} {k : ℕ} {a b c d : ℝ}

namespace PairRate
variable {f g : V → ℝ} (hu : Tendsto U l atTop)

theorem neg {f g : V → E} (h : PairRate l U x y k a b f g) (hu : Tendsto U l atTop) :
    PairRate l U x y k a b (-f) (-g) :=
  h.linear hu (-ContinuousLinearMap.id ℝ E)

private theorem derivative (hf : NearDiff l x f) (hn : ∀ᶠ i in l, f (x i) ≠ 0) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt f⁻¹ (-((f z)⁻¹*(f z)⁻¹) • fderiv ℝ f z) z := by
  filter_upwards [hf,hn] with i hi hn
  filter_upwards [hi,hi.self_of_nhds.continuousAt.tendsto.eventually_ne hn] with z hd hz
  rw [← pow_two,inv_pow]
  exact (hasDerivAt_inv hz).comp_hasFDerivAt z hd.hasFDerivAt

include hu
theorem inverse (h : PairRate l U x y k a b f g)
    (hf : ∀ᶠ i in l, f (x i) ≠ 0) (hg : ∀ᶠ i in l, g (y i) ≠ 0)
    (he : Rate l U (-a) (f⁻¹ ∘ x)) (hh : Rate l U (-a) (g⁻¹ ∘ y)) :
    PairRate l U x y k (-a) b f⁻¹ g⁻¹ := by
  induction k with
  | zero =>
    have ht := he.product hh (v := fun i => (f (x i))⁻¹*(g (y i))⁻¹)
      (Eventually.of_forall fun _ => (norm_mul _ _).le)
    have hz := ht.product h.gap.value.neg (v := fun i => (f (x i))⁻¹*(g (y i))⁻¹ * -(f (x i) - g (y i)))
      (Eventually.of_forall fun _ => (norm_mul _ _).le)
    rw [show -a + -a + (a+b) = -a + b by ring] at hz
    refine ⟨he,hh,hz.congr ?_⟩
    filter_upwards [hf,hg] with i hf hg
    change _ = (f (x i))⁻¹ - (g (y i))⁻¹
    field_simp
    ring
  | succ k ih =>
    have hi := ih h.lower
    have ht := ((hi.bilin hu hi (ContinuousLinearMap.mul ℝ ℝ)).neg hu).bilin hu h.diff (ContinuousLinearMap.lsmul ℝ ℝ)
    rw [show -a + -a + a = -a by ring] at ht
    have ha := derivative h.left.2.1 hf
    have hb := derivative h.right.2.1 hg
    exact construct (JetRate.construct he ha (by rw [sub_zero]; exact ht.left))
      (JetRate.construct hh hb (by rw [sub_zero]; exact ht.right)) hi.gap.value ha hb ht

theorem quotient {p q : V → ℝ} (h : PairRate l U x y k a b f g) (t : PairRate l U x y k a b p q)
    (hf : ∀ᶠ i in l, p (x i) ≠ 0) (hg : ∀ᶠ i in l, q (y i) ≠ 0)
    (he : Rate l U (-a) (p⁻¹ ∘ x)) (hh : Rate l U (-a) (q⁻¹ ∘ y)) :
    Jets l U b x y k (f/p) (g/q) := by
  have ht := h.bilin hu (t.inverse hu hf hg he hh) (ContinuousLinearMap.mul ℝ ℝ)
  rw [add_neg_cancel] at ht
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact ht.jets

end PairRate

end Hilbert16.Insertion

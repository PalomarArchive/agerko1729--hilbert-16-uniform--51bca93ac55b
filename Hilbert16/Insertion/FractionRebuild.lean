module

public import Hilbert16.Insertion.FractionDiff
public import Hilbert16.Insertion.RebuildInverse

@[expose] public section

/-! Rebuilding a fraction at one fixed depth for both of its leaves. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (C : A.Contacts F m)
  {K : GraphRules} (D : K.Differential) (W : K.WidthRules)
open Reexpansion
variable (h : K.Signed B F) (f : K.Fraction B)

def Fraction.approx (n : ℕ) : B.Scalar := rebuild C f.num n / rebuild C f.den n

include h D W in
theorem Fraction.jets {ι : Type*} {l : Filter ι} (L : Floor l) {x : ℕ → ι → B.box.X × B.box.Y}
    (hx : ∀ᶠ n in atTop, Tendsto (x n) l B.box.ranges)
    (hw : ∀ᶠ n in atTop, ∃ M : ℝ, ∀ᶠ i in l, |pivot C (x n i)| ≤ M * L.r i)
    (hv : f.Visible (lifts L) (freeze C ∘ points x)) (k : ℕ) :
    Reexpansion.Jets (lifts L) (points x) (points x) k
      (fun _ => f.read ∘ freeze C) (family (Fraction.approx C f)) := by
  have hk := (Leaf.pivot C h).core D W
  have ht := rebuild_jets C L hk (f.leaf.core D W) hx hw k
  have ha := rebuild_inverse C L hk hx hw (f.denom.core D W) hv k
  exact ht.bilin ha (ContinuousLinearMap.mul ℝ ℝ)

include h D W in
theorem Fraction.approx_signed {E : Chart} {p : E.box.X × E.box.Y → B.box.X × B.box.Y}
    (pull : ∀ {f}, K.Signed B f → K.Signed E (f ∘ p))
    (ht : Tendsto (p ∘ E.box.slice) E.box.slices B.box.ranges)
    (L : Floor E.box.slices) {M : ℝ} (hw : ∀ᶠ i in E.box.slices, |pivot C (p (E.box.slice i))| ≤ M * L.r i)
    {q n : ℕ} (hn : q+1 < n) {c : ℝ} (hc : 0 < c)
    (hd : ∀ᶠ i in E.box.slices, c * L.r i^q ≤ f.den (p (E.box.slice i))) :
    K.Signed E (Fraction.approx C f n ∘ p) := by
  have hf := pull (Differential.rebuild C h D f.leaf.signed n)
  have hu : K.Signed E ((Insertion.rebuild C f.den n ∘ p)⁻¹) := by
    rcases f.nonneg.eq_or_lt with hz | hp
    · have he : f.den = 1 := by rw [Fraction.den,← hz,B.W.one]
      have hr := rebuild_bound C L ht hw ((Leaf.pivot C h).core D W) (f.denom.core D W) (by omega : 1 < n)
      have hd : Tendsto (fun i => 1 - Insertion.rebuild C f.den n (p (E.box.slice i))) E.box.slices (𝓝 0) := by
        apply squeeze_zero_norm' _ L.zero
        simpa only [comp_apply,he,Pi.one_apply,pow_one,Real.norm_eq_abs] using hr
      have hm := hd.const_sub 1
      simp only [sub_zero,sub_sub_cancel] at hm
      exact D.inv (pull (Differential.rebuild C h D f.denom.signed n)) ⟨1,one_ne_zero,hm⟩
    exact Differential.rebuilt_inverse C h D W hp pull ht L hw hn hc hd
  exact hf.from_mem ((K.algebra E).mul_mem hf.mem hu.mem)

end Hilbert16.Insertion.GraphRules

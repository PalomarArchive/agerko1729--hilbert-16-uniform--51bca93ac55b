module

public import Hilbert16.Insertion.RebuildError
public import Hilbert16.Insertion.VisibleRoot
public import Hilbert16.Reexpansion.Stability

@[expose] public section

/-! Rebuilt visible divisors have relatively small errors. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
open Reexpansion
variable {ι : Type*} {l : Filter ι} (L : Floor l) (hc : Core B.ranges (pivot C))
  {x : ℕ → ι → B.X × B.Y} (hx : ∀ᶠ n in atTop, Tendsto (x n) l B.ranges)
  (hw : ∀ᶠ n in atTop, ∃ M : ℝ, ∀ᶠ i in l, |pivot C (x n i)| ≤ M * L.r i)
  {g : B.Scalar} (hg : Core B.ranges g)
include hc hx hw hg

theorem rebuild_inverse (hv : (lifts L).Visible (fun q => g (freeze C (points x q)))) (k : ℕ) :
    Reexpansion.Jets (lifts L) (points x) (points x) k
      (fun _ => (g ∘ freeze C)⁻¹) (family fun n => (rebuild C g n)⁻¹) := by
  have ht := rebuild_jets C L hc hg hx hw k
  have hu : ∀ᶠ q in depths l, IsUnit (g (freeze C (points x q))) :=
    hv.nonzero.mono fun _ h => isUnit_iff_ne_zero.mpr h
  have he : Ring.inverse = (Inv.inv : ℝ → ℝ) := funext Ring.inverse_eq_inv
  have h := (ht.stability hu (by rw [he]; exact hv.inverse)).2
  rw [he] at h
  exact h

theorem rebuild_unit (hv : (lifts L).Visible (fun q => g (freeze C (points x q)))) :
    ∀ᶠ n in atTop, Tendsto (fun i => rebuild C g n (x n i) / g (freeze C (x n i))) l (𝓝 1) := by
  have he := (rebuild_jets C L hc hg hx hw 0).symm.value.error.div hv
  filter_upwards [fixed_zero he,(at_depth _).mp hv.nonzero] with n hn hu
  have ht := hn.add_const 1
  rw [zero_add] at ht
  refine ht.congr' (hu.mono fun i hi => ?_)
  change (rebuild C g n (x n i) - g (freeze C (x n i))) / g (freeze C (x n i)) + 1 = _
  rw [sub_div,div_self hi,sub_add_cancel]

omit hx hw hg
variable {α : Type} {D : System α} {G : StateGraph D B} (ht : G.Tame)
  {a : Exponent (D.n+1)} (ha : 0 < a)
include ht ha

theorem active_divisor {z : ι → B.X × B.Y} (hz : Tendsto z l B.ranges)
    {M : ℝ} (hh : ∀ᶠ i in l, |pivot C (z i)| ≤ M * L.r i)
    (hv : L.Visible (G.W.monomial a ∘ freeze C ∘ z) ∨ L.Visible (G.W.monomial a ∘ z)) :
    Tendsto (fun i => G.W.monomial a (freeze C (z i)) / G.W.monomial a (z i)) l (𝓝 1) := by
  let d := G.W.monomial a
  have hm := (change_goes C).comp hz
  have he : ∀ᶠ i in l, realize C (changePivot C (z i)) = z i :=
    (hz.eventually ((change_recover C hc).filter_mono B.ranges_le_nearby)).mono fun _ h => h.2
  have hr := divisor_ratio C ht hc.slope ha (tendsto_fst.comp hm) (tendsto_snd.comp hm) hh
    (hv.imp_right fun h => h.congr (he.mono fun _ h => congrArg d h.symm))
  have hu := hr.inv₀ one_ne_zero
  rw [inv_one] at hu
  refine hu.congr' (he.mono fun i hi => ?_)
  change (d (realize C (changePivot C (z i))) / d (freeze C (z i)))⁻¹ = _
  rw [inv_div,hi]

end Hilbert16.Insertion

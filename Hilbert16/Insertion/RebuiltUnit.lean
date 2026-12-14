module

public import Hilbert16.Insertion.RebuiltRates

@[expose] public section

/-! At any positive Taylor depth the ratio of the rebuilt weight
to the active weight is one up to an error of rate one. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}

variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m) {u : B.Scalar}
  (hp : Core B.ranges (pivot C))
  {p : V → B.X × B.Y} (hx : Tendsto (p ∘ x) l B.ranges)

variable (L : Floor l) (hf : ∀ j, Dampens l (clock L) (p ∘ x) j u)
    (hd : NearDiff l x p) (ht : JetRate l (clock L) x 0 k 0 (fderiv ℝ p))
    (hw : JetRate l (clock L) x 0 k 1 (pivot C ∘ p))
    {N : ℕ} (hv : IntervalPower L N (u ∘ p ∘ x)) (hz : ∀ z, u z ≠ 0)

include hp hx hf hd ht hw hv hz in
theorem rebuilt_unit (n : ℕ) :
    JetRate l (clock L) x 0 k 1 (((rebuild C u (n+1) / u) - 1) ∘ p) := by
  have he : (rebuild C u (n+1) / u) - 1 = (rebuild C u (n+1) - u) * u⁻¹ := by
    funext z
    simp only [Pi.sub_apply,Pi.one_apply,Pi.mul_apply,Pi.inv_apply,sub_mul,
      mul_inv_cancel₀ (hz _),div_eq_mul_inv]
  rw [he]
  have hh : Implicit.Jets l (clock L) 1 x x k (((rebuild C u (n+1) - u) * u⁻¹) ∘ p) (fun _ => 0) := by
    apply jets_descent
    intro t h
    have hs : Tendsto id (t : Filter ι) l := tendsto_id.mono_left h
    have hu := (time L).mono_left h
    obtain ⟨a,_,ha⟩ := hv.sharp t h
    have h₁ (j) : JetRate t (clock L) (p ∘ x) 0 j a u := many_roots hu ha.rate ((hf j).pull hs)
    have h₂ : JetRate t (clock L) (p ∘ x) 0 k (-a) u⁻¹ := inverse_roots hu ha.nonzero ha.inverse ((hf k).pull hs)
    have hb := relative_rebuild C hp (hx.mono_left h) hu h₁ (hd.filter_mono h) (rate_pull ht hs) (rate_pull hw hs) n
    have hc := rate_comp hu (hd.filter_mono h) (rate_pull ht hs) h₂
    have hh := hb.bilin hc hu (ContinuousLinearMap.mul ℝ ℝ)
    rw [show a+1+-a = 1 by ring] at hh
    exact hh.jets zero_le_one
  have hs := JetRate.of_comparison hh
  simp only [sub_zero] at hs
  exact hs

end Hilbert16.Insertion

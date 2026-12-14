module

public import Hilbert16.Elimination.Factors

@[expose] public section

/-!
# Tolerances in the coarse branch (§§8.72, 8.77)

The data are indexed by an arbitrary filter, which can
include a varying point of a trial box. The required centre
tolerance is fixed before the transverse exponent is chosen.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination
variable {ι : Type*} {l : Filter ι} {m : ℕ} {L : Floor l} {r : ι → ℝ}

namespace Floor
variable (L : Floor l) {f : ι → ℝ} {n k : ℕ}

def Within (n : ℕ) (f : ι → ℝ) : Prop := ∃ C : ℝ, ∀ᶠ i in l, |f i| ≤ C * L.r i^n

variable {L}

theorem Within.weaken (h : L.Within n f) (hk : k ≤ n) : L.Within k f := by
  obtain ⟨C,h⟩ := h
  refine ⟨|C|,?_⟩
  filter_upwards [L.valid,h] with i hi hf
  exact hf.trans (mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one hi.1.le hi.2 hk)
    (pow_nonneg hi.1.le _) (abs_nonneg _))

theorem Within.ratio (h : L.Within n f) (hk : k < n) :
    Tendsto (fun i => f i / L.r i^k) l (𝓝 0) := by
  obtain ⟨C,h⟩ := h.weaken (show k+1 ≤ n from hk)
  have hc : Tendsto (fun i => C * L.r i) l (𝓝 0) := by simpa using L.zero.const_mul C
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [h,L.pos] with i hi hp
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _)]
  simpa only [pow_succ',mul_assoc] using hi

theorem within_of_ratio {u : ℝ} (h : Tendsto (fun i => f i / L.r i^n) l (𝓝 u)) :
    L.Within n f := by
  refine ⟨|u|+1,?_⟩
  filter_upwards [h.abs.eventually (eventually_le_nhds (lt_add_one _)),L.pos] with i hi hp
  rwa [abs_div,abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _)] at hi

end Floor

namespace Centre
variable (D : Centre l m) {J M : ℕ}

/-- Dividing by the tolerance scale, rather than by the
possibly much smaller transverse scale, decouples the choices. -/
theorem coarse (hJ : M < J) (hw : L.Within J D.w)
    (hc : L.Within (M*(2*m.factorial)+1) D.H) :
    Tendsto (fun i => D.field i / L.r i^M) l (𝓝 0) := by
  have hu := hw.ratio hJ
  have hh := hc.ratio (lt_add_one _)
  simp_rw [pow_mul (L.r _) M] at hh
  have ht := D.dominant hu hh
  have hm : 0 < m := by have := D.hm; omega
  have he : D.principal 0 = 0 := by simp [principal,zero_pow hm.ne']
  rw [he] at ht
  have hk : Tendsto (fun i => D.field i / (L.r i^M)^m * (L.r i^M)^(m-1)) l (𝓝 0) := by
    simpa only [zero_mul] using ht.mul ((L.zero.pow M).pow (m-1))
  refine hk.congr' ?_
  filter_upwards [L.pos] with i hi
  have h₁ : (L.r i^M)^m = (L.r i^M)^(m-1) * L.r i^M := by rw [← pow_succ,Nat.sub_add_cancel hm]
  rw [h₁]
  field_simp

/-- This tolerance gives the transverse unit even when the
exact centre mass is zero. -/
theorem promoted {v : ℝ} (hw : Tendsto (fun i => D.w i / L.r i) l (𝓝 v))
    (hc : L.Within (2*m.factorial+1) D.H) :
    Tendsto (fun i => D.field i / L.r i^m) l (𝓝 (D.principal v)) :=
  D.dominant hw (hc.ratio (lt_add_one _))

/-- The dominant branches cannot occur in negligible mode. -/
theorem visible_of_dominant (hw : L.Visible D.w)
    (hc : Tendsto (fun i => D.H i / D.w i ^ (2*m.factorial)) l (𝓝 0)) : L.Visible D.field := by
  have he : Tendsto (fun i => D.w i / D.w i) l (𝓝 1) :=
    tendsto_const_nhds.congr' (hw.nonzero.mono fun _ hi => (div_self hi).symm)
  exact (hw.pow m).of_ratio (D.dominant he hc) (D.principal_nonzero one_ne_zero)

end Centre
end Hilbert16.Elimination
